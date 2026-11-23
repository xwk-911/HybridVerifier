"""Resolve generic adapter configuration; providers own their model options."""
from __future__ import annotations

import json
import math
from pathlib import Path
import shlex
import sys

from hybrid_update_protocol import content_hash

CONFIG_SCHEMA = 'qcp.updater-config.v1'
DEFAULT_CONFIG = Path(__file__).resolve().parents[1] / 'updater.json'
DEFAULT_MAX_INPUT_CHARS = 800_000


def validate_config(value):
    if not isinstance(value, dict) or set(value) - {
            'schema', 'command', 'transport', 'env', 'identity', 'timeout_seconds',
            'max_input_chars', 'checkpoint'}:
        raise ValueError('Invalid updater configuration keys')
    if value.get('schema', CONFIG_SCHEMA) != CONFIG_SCHEMA:
        raise ValueError('Unsupported updater configuration schema')
    command = value.get('command')
    if not isinstance(command, list) or not command or any(not isinstance(v, str) or not v or '\0' in v for v in command):
        raise ValueError('Updater command must be a nonempty argv array')
    transport = value.get('transport', 'prompt-stdio')
    if transport not in {'prompt-stdio', 'json-stdio', 'legacy-env'}:
        raise ValueError('Updater transport must be prompt-stdio, json-stdio or legacy-env')
    env = value.get('env', {})
    if (not isinstance(env, dict) or any(not isinstance(k, str) or not k or '=' in k or '\0' in k
            or not isinstance(v, str) or '\0' in v for k, v in env.items())):
        raise ValueError('Updater env must contain valid string environment entries')
    identity = value.get('identity', {})
    if not isinstance(identity, dict) or any(not isinstance(k, str) or not isinstance(v, str) for k, v in identity.items()):
        raise ValueError('Updater identity must contain string metadata')
    timeout = value.get('timeout_seconds', 60)
    if type(timeout) not in {int, float} or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError('Updater timeout must be positive and finite')
    limit = value.get('max_input_chars', DEFAULT_MAX_INPUT_CHARS)
    if type(limit) is not int or limit < 1:
        raise ValueError('Updater max_input_chars must be a positive integer')
    checkpoint = value.get('checkpoint')
    if checkpoint is not None:
        import re
        if (not isinstance(checkpoint, dict) or set(checkpoint) != {'directory', 'context_sha256'}
                or not isinstance(checkpoint['directory'], str) or not checkpoint['directory']
                or '\0' in checkpoint['directory']
                or not isinstance(checkpoint['context_sha256'], str)
                or not re.fullmatch(r'[0-9a-f]{64}', checkpoint['context_sha256'])):
            raise ValueError('Updater checkpoint requires directory and bound context_sha256')
        if transport == 'legacy-env':
            raise ValueError('Updater checkpoints require a bound stdio protocol')
    return {**value, 'schema': CONFIG_SCHEMA, 'transport': transport,
            'env': env, 'identity': identity, 'timeout_seconds': timeout,
            'max_input_chars': limit}


def resolve_config(path=None):
    path = Path(path) if path is not None else DEFAULT_CONFIG
    if not path.is_file():
        raise ValueError(f'Updater configuration not found: {path}; copy updater.example.json '
                         'to updater.json, use --updater-config, or select --update-mode gradual')
    value = validate_config(json.loads(path.read_text()))
    # Expand only this documented literal, never shell/environment syntax.
    base = str(path.resolve().parent)
    value['command'] = [word.replace('{config_dir}', base) for word in value['command']]
    if value.get('checkpoint') is not None:
        value['checkpoint'] = {**value['checkpoint'], 'directory': str(
            (Path(base) / value['checkpoint']['directory'].replace('{config_dir}', base)).resolve())}
    return validate_config(value)


def manifest(config):
    """Hash explicit environment values instead of disclosing credentials."""
    return {k: v for k, v in config.items() if k != 'env'} | {
        'env_sha256': content_hash(config.get('env', {})),
        'config_sha256': content_hash(config)}


def native_command(root: Path):
    return shlex.join([sys.executable, str(root/'scripts/hybrid_updater.py')])
