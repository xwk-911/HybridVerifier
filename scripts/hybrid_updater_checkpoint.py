"""Persist validated updater progress; native C execution still rebuilds state.

Only analysis/request IDs may change on restart. The caller binds the complete
input environment; boundary membership, paths, states and executed events must
still match. A stored patch never becomes a symbolic assertion or a proof.
"""
from __future__ import annotations

from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile

from hybrid_update_protocol import content_hash, response_for, validate_request, validate_response
from hybrid_updater_config import manifest

SCHEMA = 'qcp.updater-checkpoint.v1'
MAX_BYTES = 128 * 1024 * 1024


def semantic_request(request):
    validate_request(request)
    payload = request['payload']
    if request['schema'] == 'qcp.updater-boundary-request.v1':
        # The rendered outer prompt contains fresh child input hashes. Its
        # exact derivation is already enforced by validate_request.
        return {'schema': request['schema'], 'boundary': payload['boundary'],
                'paths': [semantic_request(path) for path in payload['paths']]}
    return {'schema': request['schema'],
            'payload': {k: v for k, v in payload.items() if k != 'analysis_id'}}


class UpdaterCheckpoint:
    def __init__(self, config):
        setting = config['checkpoint']
        self.root = Path(setting['directory'])
        self.context = setting['context_sha256']
        # Storage location and execution limits do not change a validated
        # transition. Provider command, environment and identity still do.
        provider = {k: v for k, v in config.items()
                    if k not in {'checkpoint', 'timeout_seconds', 'max_input_chars'}}
        scripts = Path(__file__).resolve().parent
        import hashlib
        protocol = {name: hashlib.sha256((scripts/name).read_bytes()).hexdigest()
                    for name in ['hybrid_update_protocol.py', 'hybrid_boundary_protocol.py',
                                 'hybrid_updater.py', 'hybrid_updater_batches.py',
                                 'hybrid_updater_checkpoint.py']}
        self.namespace = content_hash({'schema': SCHEMA, 'context': self.context,
                                       'provider': manifest(provider), 'runtime': protocol})
        self.root.mkdir(parents=True, exist_ok=True)
        if self.root.is_symlink() or not self.root.is_dir():
            raise ValueError('Updater checkpoint storage must be an owned directory')

    def key(self, request, parent):
        return content_hash({'namespace': self.namespace,
                             'parent': semantic_request(parent),
                             'request': semantic_request(request)})

    def path(self, key):
        return self.root/(key+'.json')

    def _read(self, path):
        try:
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        except FileNotFoundError:
            return None
        import stat
        with os.fdopen(fd, 'rb') as stream:
            info = os.fstat(stream.fileno())
            if not stat.S_ISREG(info.st_mode) or info.st_size > MAX_BYTES:
                raise ValueError('Invalid updater checkpoint file')
            raw = stream.read(MAX_BYTES+1)
        if len(raw) != info.st_size:
            raise ValueError('Updater checkpoint changed while reading')
        return json.loads(raw)

    def load(self, request, parent):
        key = self.key(request, parent)
        record = self._read(self.path(key))
        if record is None:
            return None, key
        if (not isinstance(record, dict) or set(record) != {
                'schema', 'key', 'namespace', 'parent', 'request', 'response', 'sha256'}
                or record['schema'] != SCHEMA or record['key'] != key
                or record['namespace'] != self.namespace
                or record['sha256'] != content_hash({k: v for k, v in record.items() if k != 'sha256'})
                or record['parent'] != content_hash(semantic_request(parent))
                or semantic_request(record['request']) != semantic_request(request)):
            raise ValueError('Updater checkpoint binding or integrity mismatch')
        patch = deepcopy(validate_response(record['request'], record['response']))
        if request['schema'] == 'qcp.updater-boundary-request.v1':
            current = {p['payload']['path_id']: p for p in request['payload']['paths']}
            for reply in patch['paths']:
                reply['input_sha256'] = current[reply['path_id']]['input_sha256']
        return validate_response(request, response_for(request, patch)), key

    def store(self, request, parent, patch):
        # Validate before publishing an immutable checkpoint, including when
        # this is a completed sub-batch of an otherwise failed boundary.
        response = response_for(request, patch)
        patch = validate_response(request, response)
        key = self.key(request, parent)
        record = {'schema': SCHEMA, 'key': key, 'namespace': self.namespace,
                  'parent': content_hash(semantic_request(parent)),
                  'request': request, 'response': response}
        record['sha256'] = content_hash(record)
        raw = (json.dumps(record, ensure_ascii=False, separators=(',', ':'))+'\n').encode()
        if len(raw) > MAX_BYTES:
            raise ValueError('Updater checkpoint exceeds its storage limit')
        fd, temporary = tempfile.mkstemp(prefix='.pending-', dir=self.root)
        try:
            with os.fdopen(fd, 'wb') as stream:
                stream.write(raw); stream.flush(); os.fsync(stream.fileno())
            try:
                # An interrupted write never replaces an accepted checkpoint.
                os.link(temporary, self.path(key), follow_symlinks=False)
            except FileExistsError:
                existing, _ = self.load(request, parent)
                if existing != patch:
                    raise ValueError('Conflicting updater checkpoint for the same transition')
        finally:
            Path(temporary).unlink(missing_ok=True)
        return key
