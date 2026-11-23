#!/usr/bin/env python3
"""Run isolated function verification (default: 4 workers, 4 updater slots)."""
from __future__ import annotations

import argparse
import json
import hashlib
import math
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import uuid

from hybrid_updater_config import manifest, native_command, resolve_config

ROOT = Path(__file__).resolve().parent.parent


def project_options(source: Path) -> tuple[Path, list[str]]:
    """Reuse the include/strategy/logic flags of a registered QCP example."""
    if source.is_relative_to(ROOT / "examples"):
        return ROOT, [f"-I{source.parent}", f"-I{ROOT / 'examples'}",
                      "-slp", str(ROOT / "examples"), "SimpleC.EE.QCP_demos_LLM",
                      "--coq-logic-path=HybridExamples"]
    for parent in source.parents:
        if parent.name != "QCP_examples":
            continue
        project = parent.parent
        runner = project / "run-example-linux.sh"
        if runner.is_file():
            for line in runner.read_text().splitlines():
                words = shlex.split(line, comments=True)
                if not words or Path(words[0]).name != "symexec":
                    continue
                inputs = [w.split("=", 1)[1].rstrip(";") for w in words
                          if w.startswith("--input-file=")]
                if not inputs or (project / inputs[0]).resolve() != source:
                    continue
                flags: list[str] = []
                i = 1
                while i < len(words):
                    word = words[i].rstrip(";")
                    if word == "-slp":
                        flags.extend(words[i:i + 3])
                        i += 3
                        continue
                    if word in {"-I", "--coq-logic-path", "--CRules", "--arch", "--endian"}:
                        flags.extend(words[i:i + 2])
                        i += 2
                        continue
                    if word.startswith(("-I", "--coq-logic-path=", "--CRules=", "--arch=", "--endian=")) or word == "--no-CRules":
                        flags.append(word)
                    i += 1
                return project, flags
        # New QCP examples still get their category and shared header paths.
        relative = source.relative_to(parent)
        logic = "SimpleC.EE." + ".".join(relative.parent.parts)
        flags = [f"-I{source.parent}", f"-I{parent}", f"--coq-logic-path={logic}"]
        for category in dict.fromkeys([relative.parts[0], "QCP_demos_human"]):
            directory = parent / category
            if directory.is_dir():
                flags += [f"-I{directory}", "-slp", str(directory), f"SimpleC.EE.{category}"]
        return project, flags
    return Path.cwd(), [f"-I{source.parent}", "-slp", str(source.parent), "SimpleC.EE",
                        "--coq-logic-path=SimpleC.EE"]


def run_environment() -> dict[str, str]:
    env = os.environ.copy()
    defaults = {
        "QCP_HYBRID_NL_CHECK": "off",
        "QCP_HYBRID_NL_UPDATE": "external",
        "QCP_HYBRID_UPDATE_POLICY": "boundary",
        "QCP_HYBRID_LOG": "1",
    }
    for key, value in defaults.items():
        env.setdefault(key, value)
    # A checker is opt-in for this invocation, never inherited accidentally.
    env['QCP_HYBRID_NL_CHECK'] = 'off'
    env.pop('QCP_HYBRID_NL_CHECK_CMD', None)
    env.pop('QCP_HYBRID_CHECKER_MODE', None)
    env['QCP_HYBRID_NL_UPDATE_CMD'] = native_command(ROOT)
    return env


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
        epilog="Extra symexec options (e.g. -I or -slp) go after --. Updater command comes from updater.json or --updater-config; .env is not loaded.")
    parser.add_argument("file", nargs="?", type=Path, help="annotated C source")
    parser.add_argument("--input-file", type=Path, help="alternative to positional file")
    parser.add_argument("-o", "--output-dir", type=Path, help="default: .run-results/symexec/<source stem>")
    parser.add_argument("--symexec-bin", type=Path, help="override the bundled symexec executable")
    parser.add_argument("--coq", action="store_true", help="export traditional Coq VCs; reject NL or nonempty optimistic heap")
    parser.add_argument("--full-json", action="store_true", help="include legacy fields and full prompts/traces in result.json")
    parser.add_argument("--debug-json", action="store_true", help="also save result.full.json from the same execution")
    parser.add_argument("--record-points", action="store_true", help="stream path-local program point states to states.jsonl")
    parser.add_argument("--updater-config", type=Path, help="command configuration JSON (default: updater.json)")
    parser.add_argument('--resume', action='store_true',
                        help='reuse validated updater replies from the previous mixed run in the same -o directory; preserve old attempt logs')
    parser.add_argument("--checker-command", help="optional external checker shell command; disabled by default")
    parser.add_argument("--update-mode", choices=["step", "gradual"], help="gradual disables updater and NL checker; otherwise preserve environment/default mode settings")
    parser.add_argument("--update-policy", choices=["step", "point", "fragment", "boundary"],
                        help="NL update scheduling policy (default: boundary; preserve an explicit environment policy)")
    parser.add_argument('--pending-mode',choices=['off','on'],default='off',
                        help='resource PendingFrame quarantine/restoration policy (default: off)')
    parser.add_argument("--dry-run", action="store_true", help="print command and effective non-secret settings without running")
    execution = parser.add_mutually_exclusive_group()
    execution.add_argument("--function-jobs", type=int,
                           help="explicit diagnostic override; default: resource-aware automatic function scheduling")
    execution.add_argument("--whole-program", action="store_true",
                           help="legacy sequential whole-program execution and native JSON (required for Coq export)")
    parser.add_argument("--updater-jobs", type=int,
                        help="optional shared updater ceiling; default: adaptive resource-aware capacity")
    parser.add_argument('--path-updater-jobs',type=int,default=1,
                        help='overlap independent path adapter requests in each native operation')
    parser.add_argument('--branch-jobs',type=int,default=1,
                        help='native workers per function (default: serial branches)')
    parser.add_argument('--task-jobs',type=int,
                        help='global native worker limit, shared by functions and branches')
    parser.add_argument('--deadline',type=float,
                        help='shared invocation budget in automatic mode (includes queue and retries); diagnostic function limits retain per-function deadlines')
    raw = list(sys.argv[1:] if argv is None else argv)
    split = raw.index("--") if "--" in raw else len(raw)
    args = parser.parse_args(raw[:split])
    extra = raw[split + 1:]
    if args.task_jobs is None and args.function_jobs is not None:
        args.task_jobs=max(args.function_jobs,args.branch_jobs)
    if not 1<=args.branch_jobs<=64 or (args.task_jobs is not None and not 1<=args.task_jobs<=64) or (args.deadline is not None and (not math.isfinite(args.deadline) or args.deadline<=0)):
        parser.error('branch and task limits must be in 1..64, and deadline positive')
    if sys.platform!='linux' and args.branch_jobs>1:
        parser.error('Branch workers require Linux pidfds and subreaper support')
    if sys.platform!='linux' and args.deadline is not None:
        parser.error('Owned function deadlines require Linux pidfds and subreaper support')
    if args.whole_program and args.branch_jobs>1:
        parser.error('Branch workers require function batch mode')
    if any(n is not None and n < 1 for n in (args.function_jobs, args.updater_jobs)):
        parser.error("job counts must be positive")
    if not 1<=args.path_updater_jobs<=64:
        parser.error('path updater jobs must be in 1..64')
    if args.path_updater_jobs>1 and (sys.platform!='linux' or args.whole_program):
        parser.error('Parallel path updaters require owned Linux function workers')
    if args.update_mode == 'gradual' and args.updater_config:
        parser.error('The gradual mode does not use an updater adapter')
    if args.update_mode == 'gradual' and args.checker_command:
        parser.error('The gradual mode does not use a checker')
    if args.coq and (args.updater_config or args.checker_command):
        parser.error('Coq export does not use model services')
    if args.resume and (args.coq or args.update_mode == 'gradual' or args.whole_program):
        parser.error('--resume requires mixed function-batch execution')
    if bool(args.file) == bool(args.input_file):
        parser.error("specify one C file, either positionally or with --input-file")
    source = (args.file or args.input_file).resolve()
    if not source.is_file():
        parser.error(f"input file does not exist: {source}")
    explicit_bin = args.symexec_bin or os.environ.get("QCP_SYMEXEC_BIN")
    if explicit_bin:
        binary = Path(explicit_bin).resolve()
    else:
        candidates = [ROOT / "linux-binary/symexec"]
        binary = next((p for p in candidates if p.is_file() and os.access(p, os.X_OK)), candidates[0])
    if not binary.is_file() or not os.access(binary, os.X_OK):
        parser.error(f"symexec executable not found: {binary}; use the supplied Linux binary or --symexec-bin")
    # The wrapper owns input/output, so forwarded options cannot silently redirect
    # the input or overwrite an unrelated result/source file.
    reserved = ("--input-file", "--input-file-path", "--coq-output-dir", "--goal-file",
                "--proof-auto-file", "--proof-manual-file", "--dump-smt-vc-file",
                "--execution-log", "--json-debug-file", "--state-events-file",
                "--pending-mode")
    if not args.whole_program:
        reserved += ("--function", "--list-functions")
        if args.coq:
            parser.error("--coq export is not supported in function batch mode; export separately")
        if any(w.startswith(("--lean", "--soundness-proof", "--program-path",
                             "--goal-file", "--proof-", "--Auto-VC-Checking")) for w in extra):
            parser.error("function batch mode does not support shared program/soundness/Lean outputs")
    if any(word.split("=", 1)[0] in reserved for word in extra):
        parser.error("input/output options are managed by the wrapper; use --input-file, -o, and --coq")
    output = (args.output_dir or ROOT / ".run-results/symexec" / source.stem).resolve()
    cwd, flags = project_options(source)
    command = [str(binary), "--Json-output", "--no-exec-info", *flags,
               f"--input-file={source}",
               f"--pending-mode={args.pending_mode}",
               f"--dump-smt-vc-file={output / 'smt-vc.txt'}",
               f"--execution-log={output / 'execution.txt'}"]
    if args.full_json:
        command.append("--full-json")
    if args.debug_json:
        command.append(f"--json-debug-file={output / 'result.full.json'}")
    if args.record_points:
        command.append(f"--state-events-file={output / 'states.jsonl'}")
    command += [f"--coq-output-dir={output}"] if args.coq else ["--no-coq-gen"]
    command += extra
    env = run_environment()
    env['QCP_HYBRID_PENDING_MODE']=args.pending_mode
    for key in list(env):
        if key.startswith(('QCP_BRANCH_','QCP_EXECUTION_')) or key in {'QCP_UPDATER_TASK_ID', 'QCP_ADAPTIVE_STATE'}:
            env.pop(key)
    if args.update_policy:
        env['QCP_HYBRID_UPDATE_POLICY'] = args.update_policy
    env["QCP_HYBRID_NL_SOURCE_FILE"] = str(source)
    env['QCP_UPDATER_PATH_JOBS']=str(args.path_updater_jobs)
    if args.update_mode:
        env['QCP_HYBRID_NL_UPDATE'] = 'external' if args.update_mode == 'step' else 'gradual'
    if args.coq:
        env['QCP_HYBRID_NL_UPDATE'] = 'gradual'
    if not args.updater_config and env['QCP_HYBRID_NL_UPDATE'] not in {'external', 'gradual', 'trace', 'preserve', 'mock', 'off', ''}:
        parser.error('Provider-specific update modes were removed; configure updater.json '
                     'and use external, or gradual without a model')
    config = None
    if args.updater_config or (not args.coq and env['QCP_HYBRID_NL_UPDATE'] == 'external'):
        try:
            saved_config = output/'updater-config.resolved.json'
            config = resolve_config(args.updater_config or (saved_config if args.resume and saved_config.is_file() else None))
            if config['transport'] != 'legacy-env' and not args.whole_program:
                from updater_resume import prepare
                config = prepare(output, source, binary, [*flags, *extra], config,
                    {'cwd': str(cwd), 'update_policy': env['QCP_HYBRID_UPDATE_POLICY'],
                     'pending_mode': args.pending_mode, 'branch_jobs': args.branch_jobs,
                     'path_updater_jobs': args.path_updater_jobs,
                     'function_jobs': args.function_jobs, 'task_jobs': args.task_jobs,
                     'checker_command': args.checker_command}, resume=args.resume, dry_run=args.dry_run)
            elif args.resume:
                parser.error('--resume requires a bound stdio updater protocol')
        except (ValueError, OSError) as exc:
            parser.error(str(exc))
        env.update(QCP_HYBRID_NL_UPDATE='external',
                   QCP_HYBRID_NL_UPDATE_CMD=native_command(ROOT),
                   QCP_UPDATER_CONFIG=str(output/'updater-config.resolved.json'),
                   QCP_UPDATER_CONFIG_SHA256=manifest(config)['config_sha256'],
                   QCP_UPDATER_RECORDS=str(output/'updater'),
                   QCP_UPDATER_ANALYSIS_ID=uuid.uuid4().hex,
                   QCP_UPDATER_SOURCE_SHA256=hashlib.sha256(source.read_bytes()).hexdigest(),
                   QCP_UPDATER_ENGINE_SHA256=hashlib.sha256(binary.read_bytes()).hexdigest())
    if args.resume and config is None:
        parser.error('--resume requires an external updater')
    # Explicit or inherited formal gradual execution has no NL service.
    # A configured mixed adapter above explicitly selects external updating.
    if env.get('QCP_HYBRID_NL_UPDATE') == 'gradual':
        env['QCP_HYBRID_NL_CHECK'] = 'off'
        if args.checker_command:
            parser.error('The gradual mode does not use a checker')
    elif args.checker_command:
        env.update(QCP_HYBRID_NL_CHECK='external', QCP_HYBRID_NL_CHECK_CMD=args.checker_command)
    if args.dry_run:
        print(json.dumps({"cwd": str(cwd), "command": command, "input_file": str(source),
            "output_dir": str(output),
            "function_jobs": 1 if args.whole_program else args.function_jobs or 'auto',
            "branch_jobs": args.branch_jobs,"task_jobs":args.task_jobs,
            "updater_jobs": 1 if args.whole_program else args.updater_jobs or 'auto',
            "execution_mode": "whole-program" if args.whole_program else "function-batch",
            "pending_mode": args.pending_mode,
            "updater_adapter": manifest(config) if config else None,
            "update_policy": env['QCP_HYBRID_UPDATE_POLICY'],
            "settings": {key: env[key] for key in (
                "QCP_HYBRID_NL_CHECK", "QCP_HYBRID_NL_UPDATE")}}, indent=2))
        return 0
    output.mkdir(parents=True, exist_ok=True)
    if config:
        (output/'updater-config.resolved.json').write_text(json.dumps(config, indent=2)+'\n')
    print(f"Executing {source}\nResults: {output}", file=sys.stderr, flush=True)
    if not args.whole_program:
        from symexec_parallel import run
        try:
            return run(command, cwd, env, output, args.function_jobs,
                       args.updater_jobs,args.branch_jobs,args.task_jobs,args.deadline,
                       pending_mode=args.pending_mode)
        except KeyboardInterrupt:
            print("Execution interrupted; function workers stopped.", file=sys.stderr)
            return 130
    try:
        with (output / "result.json").open("w") as stdout, (output / "qcp.log.jsonl").open("w") as stderr:
            result = subprocess.run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr)
    except OSError as exc:
        print(f"Cannot run symexec: {exc}", file=sys.stderr)
        return 1
    try:
        data = json.loads((output / "result.json").read_text())
    except (ValueError, OSError):
        print("No valid JSON result; inspect qcp.log.jsonl", file=sys.stderr)
        return result.returncode or 1
    import proof_dependencies
    proof_graph=proof_dependencies.audit(data)
    (output/'proof-dependency-graph.json').write_text(json.dumps(proof_graph,indent=2)+'\n')
    if not proof_graph['valid']:
        # Preserve the exact native result before refusing its success marker.
        shutil.copy2(output/'result.json',output/'native-result.json')
        data=dict(data) if isinstance(data,dict) else {}
        data.update(native_verification_status=data.get('verificationStatus'),
            verificationStatus='invalid_proof_dependencies',result='invalid_proof_dependencies',
            symbolic_verified=False,execution_complete=False,proof_status='not_claimed',
            proof_dependency_graph=proof_graph)
        (output/'result.json').write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
        print('Invalid native proof dependency graph; original result retained in native-result.json',file=sys.stderr)
        return result.returncode or 2
    print(f"Hybrid states: {output / 'execution.txt'}", file=sys.stderr)
    if "verificationStatus" in data:
        print(f"verificationStatus: {data['verificationStatus']}", file=sys.stderr)
    if result.returncode and data.get("errormessage"):
        print(f"Error: {json.dumps(data['errormessage'], ensure_ascii=False)}", file=sys.stderr)
    # Keep the verifier's exit status. Unchecked NL obligations may yield failed
    # even though symbolic execution and updater transitions were exported.
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
