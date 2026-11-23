#!/usr/bin/env python3
"""Replay explicitly recorded step patches for deterministic engine comparisons.

This is a test adapter, not an updater-result cache or a semantic oracle. A
missing transition fails rather than inventing a patch or a pending decision.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from hybrid_update_protocol import content_hash, response_for, validate_request, validate_response

FIXTURE_SCHEMA = 'qcp.updater-replay.v1'


def transition_key(request):
    payload = validate_request(request)['payload']
    # Each replay is a new analysis with fresh response IDs. All semantic
    # fields, including source/engine versions, path and pending input, remain
    # part of the key. This does not authorize native execution-state reuse.
    return content_hash({k: v for k, v in payload.items() if k != 'analysis_id'})


def load_fixture(value):
    if (not isinstance(value, dict) or set(value) != {'schema', 'entries'}
            or value['schema'] != FIXTURE_SCHEMA or not isinstance(value['entries'], list)):
        raise ValueError('Invalid updater replay fixture')
    entries = {}
    for row in value['entries']:
        if not isinstance(row, dict) or set(row) != {'request', 'patch'}:
            raise ValueError('Replay entries require exactly request and patch')
        request = validate_request(row['request'])
        patch = response_for(request, row['patch'])['patch']
        key = transition_key(request)
        if key in entries and entries[key] != patch:
            raise ValueError('Conflicting patches for the same replay transition')
        entries[key] = patch
    return entries


def replay(request, entries):
    key = transition_key(request)
    if key not in entries:
        raise ValueError('Unrecorded updater transition: ' + key)
    # Bind to the CURRENT request, never return a recorded response envelope.
    return response_for(request, entries[key])


def capture(records):
    rows = []
    for path in sorted(records.glob('*/request.json')):
        run = json.loads(path.with_name('run.json').read_text())
        if run.get('status') != 'completed' or run.get('returncode') != 0:
            raise ValueError('Cannot capture an incomplete or failed updater request: ' + str(path.parent))
        request = validate_request(json.loads(path.read_text()))
        response = json.loads(path.with_name('response.json').read_text())
        patch = validate_response(request, response)
        rows.append({'request': request, 'patch': patch})
    if not rows:
        raise ValueError('No completed updater requests to capture')
    fixture = {'schema': FIXTURE_SCHEMA, 'entries': rows}
    load_fixture(fixture)  # Reject inconsistent duplicate transitions atomically.
    return fixture


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    record = commands.add_parser('capture', help='convert completed bridge records to a fixture')
    record.add_argument('records', type=Path)
    record.add_argument('-o', '--output', type=Path, required=True)
    run = commands.add_parser('replay', help='serve one JSON-stdio updater request')
    run.add_argument('fixture', type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == 'capture':
            fixture = capture(args.records)
            # Existing fixtures are part of the comparison evidence.
            with args.output.open('x') as output:
                output.write(json.dumps(fixture, ensure_ascii=False, indent=2) + '\n')
        else:
            entries = load_fixture(json.loads(args.fixture.read_text()))
            print(json.dumps(replay(json.load(sys.stdin), entries), ensure_ascii=False))
        return 0
    except (ValueError, OSError) as exc:
        print('Updater replay failed: ' + str(exc), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
