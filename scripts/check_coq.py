#!/usr/bin/env python3
"""Cleanly compile case proofs and check their final modules with coqchk."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def coq_tokens(text):
    """Ignore nested comments and strings when auditing assumption commands."""
    words, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('(*', i):
            depth += 1
            i += 2
        elif depth and text.startswith('*)', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text.startswith('""', i):
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif text[i].isalpha() or text[i] == '_':
            end = i + 1
            while end < len(text):
                if text[end].isalnum() or text[end] in "_'":
                    end += 1
                elif text[end] == '.' and end + 1 < len(text) and (text[end + 1].isalpha() or text[end + 1] == '_'):
                    end += 1
                else:
                    break
            words.append(text[i:end])
            i = end
        elif text[i] == '.' and (i + 1 == len(text) or text[i + 1].isspace() or text.startswith('(*', i + 1)):
            words.append('.')
            i += 1
        else:
            i += 1
    if depth:
        raise ValueError('Unclosed Coq comment')
    return words


def unproved_commands(text):
    tokens = coq_tokens(text)
    found = set(tokens) & {'Admitted', 'admit'}
    sentence = []
    for word in [*tokens, '.']:
        if word != '.':
            sentence.append(word)
            continue
        if sentence and sentence[0] not in {'Require', 'From', 'Import', 'Export'}:
            found.update(set(sentence) & {'Axiom', 'Axioms', 'Parameter', 'Parameters'})
            if any(sentence[i:i+2] == ['Declare', 'Module'] for i in range(len(sentence)-1)):
                found.add('Declare Module')
        sentence = []
    return found


def project_flags(path):
    words = shlex.split(path.read_text(), comments=True)
    flags, mappings, i = [], [], 0
    while i < len(words):
        word = words[i]
        if word in ('-R', '-Q'):
            if i + 2 >= len(words):
                raise ValueError('Incomplete Coq mapping')
            physical = (path.parent / words[i + 1]).resolve()
            logical = words[i + 2]
            flags += [word, str(physical), logical]
            mappings.append((physical, logical))
            i += 3
        elif word == '-I':
            flags += [word, str((path.parent / words[i + 1]).resolve())]
            i += 2
        elif word.endswith('.v'):
            i += 1
        else:
            raise ValueError('Unsupported _CoqProject option: ' + word)
    return flags, mappings


def check(args):
    project = args.coq_project.resolve()
    directory = args.directory.resolve()
    output = (args.output_dir or directory / '.coq-check').resolve()
    output.mkdir(parents=True, exist_ok=True)
    flags, mappings = project_flags(project)
    sources = sorted(p.resolve() for p in directory.rglob('*.v'))
    if not sources:
        raise ValueError('No Coq sources found in ' + str(directory))
    frozen = {str(p): sha(p) for p in sources}
    receipts = []
    result = {'status': 'failed', 'source_hashes': frozen, 'checked_modules': [],
              'coqchk_bytecode_compiler': args.bytecode_compiler,
              'recursive_dependency_check': args.dependency_check == 'recursive',
              'proof_scope': 'Case proofs and final interfaces; existing QCP automatic admissions and framework assumptions remain'}

    def persist():
        (output / 'compiler-receipts.json').write_text(json.dumps(receipts, indent=2) + '\n')
        (output / 'result.json').write_text(json.dumps(result, indent=2) + '\n')

    def invoke(argv):
        started = time.monotonic()
        try:
            proc = subprocess.run(argv, cwd=project.parent, capture_output=True, timeout=args.timeout_seconds)
            row = {'argv': argv, 'returncode': proc.returncode, 'timeout': False,
                   'stdout': proc.stdout.decode(errors='replace'), 'stderr': proc.stderr.decode(errors='replace')}
        except subprocess.TimeoutExpired:
            row = {'argv': argv, 'returncode': 124, 'timeout': True, 'stdout': '', 'stderr': 'Coq tool timed out'}
        row['wall_seconds'] = time.monotonic() - started
        if argv[0] == 'coqc':
            source = Path(argv[-1])
            row['source_sha256'] = sha(source)
            if row['returncode'] == 0:
                row['object_sha256'] = sha(source.with_suffix('.vo'))
        receipts.append(row)
        persist()
        if row['returncode']:
            raise RuntimeError(row['stderr'] or 'Coq command failed')
        return row['stdout']

    try:
        for source in sources:
            if not source.name.endswith(('_proof_auto.v', '_goal.v')):
                forbidden = unproved_commands(source.read_text())
                if forbidden:
                    raise ValueError('Unproved case-local assumptions in ' + str(source) + ': ' + ', '.join(sorted(forbidden)))
            for suffix in ('.vo', '.vos', '.vok', '.glob'):
                source.with_suffix(suffix).unlink(missing_ok=True)
        dependencies = [Path(p).resolve() for p in shlex.split(invoke(['coqdep', *flags, '-sort', *map(str, sources)]))]
        result['external_dependency_objects_sha256'] = {
            str(p.with_suffix('.vo')): sha(p.with_suffix('.vo')) for p in dependencies
            if p not in sources and p.with_suffix('.vo').is_file()}
        order = [p for p in dependencies if p in sources]
        if sorted(order) != sources:
            raise ValueError('Dependency sorter did not cover all case sources')
        for source in order:
            if sha(source) != frozen[str(source)]:
                raise ValueError('Coq source changed during checking')
            invoke(['coqc', *flags, str(source)])
        modules = list(args.module or [])
        if not modules:
            for source in sources:
                if not source.name.endswith('_goal_check.v'):
                    continue
                candidates = [(p, logical) for p, logical in mappings if source.is_relative_to(p)]
                if not candidates:
                    raise ValueError('No Coq logical mapping for ' + str(source))
                physical, logical = max(candidates, key=lambda item: len(item[0].parts))
                modules.append(logical + '.' + '.'.join(source.relative_to(physical).with_suffix('').parts))
        if not modules:
            raise ValueError('No *_goal_check.v found; provide --module for an explicit final interface')
        all_case_modules = []
        for source in sources:
            candidates = [(p, logical) for p, logical in mappings if source.is_relative_to(p)]
            if not candidates:
                raise ValueError('No Coq logical mapping for ' + str(source))
            physical, logical = max(candidates, key=lambda item: len(item[0].parts))
            all_case_modules.append(logical + '.' + '.'.join(source.relative_to(physical).with_suffix('').parts))
        checked = list(dict.fromkeys([*all_case_modules, *modules]))
        selection = checked if args.dependency_check == 'recursive' else [arg for module in checked for arg in ('-norec', module)]
        invoke(['coqchk', '-silent', '-bytecode-compiler', args.bytecode_compiler, *flags, *selection])
        if {str(p): sha(p) for p in sources} != frozen:
            raise ValueError('Coq sources changed during checking')
        result.update(status='passed', compiled_sources=len(sources), checked_modules=checked,
                      final_interfaces=modules,
                      dependency_scope='Recursive import closure' if args.dependency_check == 'recursive'
                                       else 'All current case modules checked; imported framework libraries trusted by recorded object hashes')
        persist()
        print(json.dumps(result, indent=2))
        return 0
    except Exception as exc:
        result['error'] = str(exc)
        persist()
        print(str(exc), file=sys.stderr)
        return 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='case Coq directory')
    parser.add_argument('--coq-project', type=Path, default=Path('_CoqProject'))
    parser.add_argument('-o', '--output-dir', type=Path)
    parser.add_argument('--module', action='append', help='explicit fully qualified final module; repeatable')
    parser.add_argument('--timeout-seconds', type=float, default=300)
    parser.add_argument('--bytecode-compiler', choices=['yes', 'no'], default='yes',
                        help='coqchk VM conversion support, independent of dependency checking scope')
    parser.add_argument('--dependency-check', choices=['case', 'recursive'], default='case',
                        help='case: check every case module against installed libraries; recursive: recheck their entire import closure')
    args = parser.parse_args()
    if not 0 < args.timeout_seconds <= 86400:
        parser.error('timeout must be positive and finite, at most 86400 seconds')
    try:
        return check(args)
    except (OSError, ValueError) as exc:
        print(str(exc), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
