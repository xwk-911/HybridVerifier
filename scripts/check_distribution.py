#!/usr/bin/env python3
"""Check the public payload for private source paths and generate its checksums."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OMIT = {'.git', '__pycache__', '.build', '.run-results', 'out'}
GENERATED = {'.vo', '.vos', '.vok', '.glob', '.aux', '.pyc', '.cache'}
PRIVATE_TREES = {'SymExec', 'compiler', 'dsl_parser', 'smt_solver', 'qcp-mcp', 'mcp', 'tui'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-manifest', action='store_true')
    args = parser.parse_args()
    files, errors = [], []
    for path in sorted(ROOT.rglob('*')):
        relative = path.relative_to(ROOT)
        if any(part in OMIT for part in relative.parts):
            continue
        if path.is_symlink():
            errors.append(f'Symlink requires review: {relative}')
            continue
        if not path.is_file() or path.suffix in GENERATED or path.name == 'SHA256SUMS':
            continue
        if path.name in {'.env', 'auth.json', 'updater.json'}:
            errors.append(f'Local configuration in payload: {relative}')
        if any(part in PRIVATE_TREES for part in relative.parts):
            errors.append(f'Private implementation or peripheral directory: {relative}')
        if path.suffix in {'.c', '.h'} and relative.parts[0] not in {'examples', '.agents'}:
            errors.append(f'Unexpected C implementation/header: {relative}')
        if path.suffix in {'.o', '.a', '.so', '.tar', '.gz', '.zip'}:
            errors.append(f'Unreviewed binary/archive: {relative}')
        data = path.read_bytes()
        personal_home = str(Path.home()).encode()
        if personal_home not in {b'/', b'/root', b'/tmp'} and personal_home in data:
            errors.append(f'Private machine path: {relative}')
        if path.suffix == '.md':
            text = data.decode('utf-8')
            for target in re.findall(r'\[[^\]]*\]\(([^)]+)\)', text):
                local = target.split('#', 1)[0]
                if local and '://' not in local and not local.startswith('mailto:') and not (path.parent / local).exists():
                    errors.append(f'Broken local link in {relative}: {target}')
        files.append((relative, hashlib.sha256(data).hexdigest()))
    for name in ['symexec', 'StrategyCheck']:
        path = ROOT / 'linux-binary' / name
        if not path.is_file():
            errors.append(f'Missing executable: {name}')
            continue
        sections = subprocess.check_output(['readelf', '-S', str(path)], text=True)
        if '.debug_' in sections:
            errors.append(f'Debug sections in executable: {name}')
    if errors:
        raise SystemExit('\n'.join(errors))
    if args.write_manifest:
        (ROOT / 'SHA256SUMS').write_text(''.join(f'{value}  {name.as_posix()}\n' for name, value in files))
    print(f'PASS: {len(files)} payload files; no executor source tree, private paths, or broken Markdown links.')


if __name__ == '__main__':
    main()
