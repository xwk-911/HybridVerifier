"""Owned syntax-only parses for proof-only external implementation inputs.

This cache contains frontend observations, never execution states or body proofs.
Its input/lookup snapshots are independent of the abstract caller's inputs.
"""
from __future__ import annotations

from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time
import uuid

import input_snapshot
from hybrid_update_protocol import content_hash
from native_branch import NativeFunctionExecution
from point_cache import _files, version
from program_structure import ControlGraph
from run_symexec import project_options

SCHEMA = 'qcp.external-body-graph.v1'
RUNTIME = ('external_body_graph.py', 'input_snapshot.py', 'point_cache.py',
           'native_branch.py', 'native_continuation.py', 'program_structure.py', 'run_symexec.py')


def _save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def _json(path):
    with input_snapshot.regular_input(path) as stream:
        return json.load(stream)


def _structure(raw):
    structure = json.loads(raw)
    if (not isinstance(structure, dict)
            or structure.get('schema') != 'qcp.program-structure.v1'
            or structure.get('complete_translation_unit') is not True
            or structure.get('analysis_mode') != 'syntax_only'
            or structure.get('proof_status') != 'not_claimed'):
        raise ValueError('Incomplete syntax-only external body observation')
    names = set()
    for function in structure['functions']:
        ControlGraph(function)
        if function['name'] in names:
            raise ValueError('Ambiguous external definition')
        names.add(function['name'])
    return structure


class ExternalBodyGraphs:
    def __init__(self, binary, output, cache_root, deadline, env, extra=()):
        self.binary, self.output, self.deadline = Path(binary), Path(output), deadline
        self.cache_root = Path(cache_root) / 'proof-body-graphs' if cache_root is not None else None
        self.extra = list(extra)
        self.env = {k:v for k,v in env.items() if not k.startswith((
            'QCP_INPUT_SNAPSHOT_', 'QCP_UPDATER_', 'QCP_BRANCH_', 'QCP_EXECUTION_',
            'QCP_NATIVE_CONTINUATION_', 'QCP_QUERY_')) and k not in {
                'QCP_HYBRID_NL_UPDATE_CMD', 'QCP_HYBRID_NL_CHECK_CMD', 'QCP_HYBRID_NL_SOURCE_FILE'}}
        self.env.update(QCP_HYBRID_NL_UPDATE='gradual', QCP_HYBRID_NL_CHECK='off',
                        QCP_HYBRID_UPDATE_POLICY='step')
        self.root = self.output / 'proof-body-graphs'
        if self.root.is_symlink():
            raise ValueError('Proof graph output cannot be a symlink')
        self.root.mkdir(exist_ok=True)
        self.profiles, self.failures, self.receipts = {}, {}, []
        self.stats = dict(native_prepasses=0, graph_cache_hits=0, failed_prepasses=0,
                          symbolic_body_executions=0, updater_calls=0)
        if self.cache_root is not None:
            self.cache_root.mkdir(parents=True, exist_ok=True)
            (self.cache_root / 'locks').mkdir(exist_ok=True)
            (self.cache_root / 'entries').mkdir(exist_ok=True)

    def remaining(self):
        value = self.deadline - time.monotonic()
        if value <= 0:
            raise TimeoutError('External proof dependency discovery exceeded query deadline')
        return value

    def binding(self, source, cwd, flags):
        runtime = Path(__file__).resolve().parent
        return dict(schema=SCHEMA, source=version(source), engine=version(self.binary),
            cwd=str(cwd), flags=flags, extra=self.extra,
            environment_sha256=content_hash(self.env),
            runtime=[version(runtime / name) for name in RUNTIME])

    @contextmanager
    def lock(self, key):
        if self.cache_root is None:
            yield
            return
        import fcntl
        with (self.cache_root / 'locks' / (key + '.lock')).open('a+b') as stream:
            while True:
                self.remaining()
                try:
                    fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    time.sleep(.005)
            try:
                yield
            finally:
                fcntl.flock(stream, fcntl.LOCK_UN)

    def validate(self, folder, binding, metadata):
        if (not isinstance(metadata, dict)
                or metadata.get('schema') != SCHEMA or metadata.get('binding') != binding
                or metadata.get('proof_valid') is not False
                or metadata.get('metadata_sha256') != content_hash({k:v for k,v in metadata.items() if k != 'metadata_sha256'})
                or _files(folder) != metadata.get('files')):
            raise ValueError('External graph observation integrity/binding mismatch')
        with input_snapshot.regular_input(folder / 'structure.json') as stream:
            raw = stream.read(metadata['structure_bytes'] + 1)
        if len(raw) != metadata['structure_bytes'] or hashlib.sha256(raw).hexdigest() != metadata['structure_sha256']:
            raise ValueError('External structure bytes changed')
        structure = _structure(raw)
        record = _json(folder / 'input-snapshot.json')
        if record.pop('directory') != 'inputs':
            raise ValueError('External graph snapshot layout changed')
        if input_snapshot.inventory(folder / 'inputs') != record or input_snapshot.changes(folder / 'inputs', record):
            raise ValueError('External graph source/include/lookup dependencies changed')
        return structure, record

    def _copy_entry(self, entry, dest, binding):
        metadata = _json(entry / 'metadata.json')
        self.validate(entry / 'payload', binding, metadata)
        shutil.copytree(entry / 'payload', dest / 'payload')
        structure, inventory = self.validate(dest / 'payload', binding, metadata)
        return structure, inventory, metadata

    def _parse(self, source, cwd, flags, binding, dest):
        payload = dest / 'payload'
        payload.mkdir()
        inputs = payload / 'inputs'
        inputs.mkdir()
        command = [str(self.binary), '--program-structure', '--no-coq-gen', '--no-strategy-gen',
                   '--no-exec-info', *flags, '--input-file=' + str(source), *self.extra]
        _save(payload / 'invocation.json', dict(argv=command, cwd=str(cwd),
            mode='syntax_only', source=version(source), updater_enabled=False))
        env = {**self.env, 'QCP_INPUT_SNAPSHOT_DIR':str(inputs), 'QCP_INPUT_SNAPSHOT_MODE':'record'}
        owner = NativeFunctionExecution(1, 1)
        self.stats['native_prepasses'] += 1
        try:
            code, timed_out = owner.invoke(command, cwd, env, payload, self.remaining(),
                stdout_path=payload / 'structure.json', stderr_path=payload / 'stderr.log')
        finally:
            if owner.receipt is not None:
                _save(payload / 'ownership.json', owner.receipt)
        if timed_out:
            raise TimeoutError('External implementation syntax prepass exceeded query deadline')
        if code:
            raise ValueError('External implementation syntax prepass returned ' + str(code))
        raw = (payload / 'structure.json').read_bytes()
        structure = _structure(raw)
        inventory = input_snapshot.inventory(inputs)
        if input_snapshot.changes(inputs, inventory) or self.binding(source, cwd, flags) != binding:
            raise ValueError('External implementation inputs changed during prepass')
        for item in inventory['files']:
            path = Path(item['path'])
            if self.output == path or self.output in path.parents or (
                    self.cache_root is not None and (self.cache_root == path or self.cache_root in path.parents)):
                raise ValueError('Proof graph outputs/cache must not contain its input dependencies')
        _save(payload / 'input-snapshot.json', dict(inventory, directory='inputs'))
        metadata = dict(schema=SCHEMA, binding=binding, structure_bytes=len(raw),
            structure_sha256=hashlib.sha256(raw).hexdigest(), files=_files(payload), proof_valid=False)
        metadata['metadata_sha256'] = content_hash(metadata)
        return structure, inventory, metadata

    def get(self, source):
        source = Path(source).absolute()
        identity = str(source)
        if identity in self.profiles:
            return self.profiles[identity]
        if identity in self.failures:
            return None
        self.remaining()
        cwd, flags = project_options(source)
        dest = Path(tempfile.mkdtemp(prefix='body-', dir=self.root))
        try:
            if sys.platform != 'linux':
                raise ValueError('Owned external body discovery requires Linux')
            binding = self.binding(source, cwd, flags)
            key = content_hash(binding)
            entry = self.cache_root / 'entries' / key if self.cache_root is not None else None
            reused = False
            with self.lock(key):
                if entry is not None and entry.exists():
                    try:
                        structure, inventory, metadata = self._copy_entry(entry, dest, binding)
                        reused = True
                    except (OSError, ValueError, KeyError, TypeError):
                        if (dest / 'payload').exists():
                            shutil.rmtree(dest / 'payload')
                if not reused:
                    structure, inventory, metadata = self._parse(source, cwd, flags, binding, dest)
                    if entry is not None:
                        staging = Path(tempfile.mkdtemp(prefix='.graph-', dir=self.cache_root))
                        try:
                            shutil.copytree(dest / 'payload', staging / 'payload')
                            _save(staging / 'metadata.json', metadata)
                            self.validate(staging / 'payload', binding, metadata)
                            if self.binding(source, cwd, flags) != binding:
                                raise ValueError('External graph context changed before cache publication')
                            if entry.exists():
                                retired = self.cache_root / 'retired'
                                retired.mkdir(exist_ok=True)
                                entry.rename(retired / (key + '-' + uuid.uuid4().hex))
                            staging.replace(entry)
                        finally:
                            if staging.exists():
                                shutil.rmtree(staging)
            if reused:
                self.stats['graph_cache_hits'] += 1
            if self.binding(source, cwd, flags) != binding:
                raise ValueError('External graph context changed during restoration')
            unit = content_hash({k:binding['source'][k] for k in ('requested', 'resolved')})
            profile = dict(unit=unit, source=str(source), cwd=cwd, folder=dest / 'payload' / 'inputs',
                           inventory=inventory, structure=structure, metadata=metadata, binding=binding,
                           output=dest / 'payload', flags=flags)
            self.profiles[identity] = profile
            self.receipts.append(dict(source=str(source), status='available', cache='hit' if reused else 'miss',
                unit=unit, structure_sha256=metadata['structure_sha256'], input_snapshot_sha256=inventory['sha256'],
                output=str((dest / 'payload').relative_to(self.output)), proof_valid=False))
            return profile
        except TimeoutError:
            raise
        except (OSError, ValueError, KeyError, TypeError) as exc:
            self.stats['failed_prepasses'] += 1
            self.failures[identity] = str(exc)
            self.receipts.append(dict(source=str(source), status='unavailable', error=str(exc),
                output=str(dest.relative_to(self.output)), proof_valid=False))
            return None

    def changes(self):
        changed = []
        for profile in self.profiles.values():
            changed.extend(input_snapshot.changes(profile['folder'], profile['inventory']))
            if self.binding(Path(profile['source']), profile['cwd'], profile['flags']) != profile['binding']:
                changed.append('external_graph_context:' + profile['source'])
            if _files(profile['output']) != profile['metadata']['files']:
                changed.append('external_graph_observation:' + profile['source'])
        return changed
