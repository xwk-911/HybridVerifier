"""Bind explicit mixed-execution retries and preserve each attempt's evidence."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import os
import uuid

from hybrid_update_protocol import content_hash
from hybrid_updater_config import manifest

SCHEMA = 'qcp.updater-resume.v1'
ARTIFACTS = ('functions', 'discovery', 'updater', 'result.json', 'result.full.json',
             'execution.txt', 'smt-vc.txt', 'qcp.log.jsonl', 'states.jsonl',
             'proof-dependency-graph.json', 'native-result.json',
             'updater-config.resolved.json', 'resume-attempt.json')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def prepare(output, source, binary, flags, config, settings, *, resume=False, dry_run=False):
    output = Path(output)
    state = output / 'updater-resume.json'
    provider = {k: v for k, v in config.items()
                if k not in {'checkpoint', 'timeout_seconds', 'max_input_chars'}}
    # Native request bindings additionally compare actual PRE/POST/events and
    # include snapshots. Bind adjacent definitions and literal adapter files too.
    inputs = {str(p): digest(p) for p in sorted(source.parent.rglob('*'))
              if p.is_file() and p.suffix in {'.c', '.h', '.v', '.strategies'}
              and not p.is_relative_to(output) and 'generated' not in p.relative_to(source.parent).parts}
    adapters = {word: digest(word) for word in config['command']
                if Path(word).is_absolute() and Path(word).is_file()}
    runtime = {name: digest(Path(__file__).parent / name) for name in
               ['run_symexec.py', 'updater_resume.py', 'hybrid_updater.py',
                'hybrid_updater_config.py', 'hybrid_updater_checkpoint.py',
                'hybrid_updater_batches.py', 'hybrid_update_protocol.py', 'hybrid_boundary_protocol.py']}
    binding = {'source': str(source), 'inputs': inputs, 'engine': digest(binary),
               'flags': flags, 'settings': settings, 'provider': manifest(provider),
               'adapter_files': adapters, 'runtime': runtime}
    previous = None
    if resume:
        if not state.is_file() or state.is_symlink():
            raise ValueError('--resume needs updater-resume.json from an earlier mixed run in the same -o directory')
        previous = json.loads(state.read_text())
        if (previous.get('schema') != SCHEMA or previous.get('binding') != binding
                or previous.get('sha256') != content_hash({k: v for k, v in previous.items() if k != 'sha256'})):
            raise ValueError('--resume inputs, runtime or updater configuration changed; start a fresh output directory')
        checkpoint = previous['checkpoint']
        if config.get('checkpoint') and config['checkpoint'] != checkpoint:
            raise ValueError('--resume checkpoint configuration differs from the previous execution')
        if not Path(checkpoint['directory']).is_dir():
            raise ValueError('--resume checkpoint directory is missing')
    else:
        checkpoint = config.get('checkpoint') or {
            'directory': str(output / 'updater-checkpoints'),
            'context_sha256': content_hash({'binding': binding, 'generation': uuid.uuid4().hex})}
    record = {'schema': SCHEMA, 'binding': binding, 'checkpoint': checkpoint}
    record['sha256'] = content_hash(record)
    if not dry_run:
        output.mkdir(parents=True, exist_ok=True)
        history = None
        if resume:
            history = output / 'history' / uuid.uuid4().hex
            history.mkdir(parents=True)
            for name in ARTIFACTS:
                path = output / name
                if path.exists():
                    shutil.move(str(path), history / name)
        Path(checkpoint['directory']).mkdir(parents=True, exist_ok=True)
        fd, temporary = tempfile.mkstemp(prefix='.resume-', dir=output)
        try:
            with os.fdopen(fd, 'w') as stream:
                json.dump(record, stream, indent=2); stream.write('\n')
                stream.flush(); os.fsync(stream.fileno())
            os.replace(temporary, state)
        finally:
            Path(temporary).unlink(missing_ok=True)
        (output / 'resume-attempt.json').write_text(json.dumps({
            'resumed': resume, 'previous_attempt': str(history) if history else None,
            'context_sha256': checkpoint['context_sha256'],
            'scope': 'Validated updater replies; native C state is rebuilt'}, indent=2)+'\n')
    return {**config, 'checkpoint': checkpoint}
