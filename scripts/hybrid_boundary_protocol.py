"""One bound updater query for independent arrivals at a semantic boundary.

The envelope changes scheduling, never path-local patch semantics. Validate all
arrivals and all replies before returning any patch to the native executor.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re
import uuid

from hybrid_update_protocol import (
    REQUEST_SCHEMA as PATH_REQUEST_SCHEMA, UPDATE_DELTA_SCHEMA,
    UPDATE_SYSTEM_PROMPT, content_hash, validate_request, validate_nl_updates,
)

REQUEST_SCHEMA = 'qcp.updater-boundary-request.v1'
RESPONSE_SCHEMA = 'qcp.updater-boundary-response.v1'
BOUNDARIES = {'loop-entry', 'loop-back', 'loop-exit', 'call-before', 'call-after',
              'return', 'specification', 'observation'}
SYSTEM_PROMPT = UPDATE_SYSTEM_PROMPT.split('Return only JSON with arrays', 1)[0] + '''

This request contains independent paths arriving at one semantic boundary.
Transform each path's own entry NL through its ordered executed events into
that path's POST. Never use another path's guard, NL, resource or event as a
premise. Shared source text is context only. Earlier invariants remain historical
snapshots unless installed as the current fixed target for that path.
Return one JSON object with a "paths" array. Include exactly one entry for every
requested path, containing its exact "path_id", exact "input_sha256", and a
"patch" object with updates, delete, add and frame_decisions. The per-path patch
format is the format described above. Path IDs and input hashes are opaque;
copy them exactly. Do not combine premises or decisions across paths.
'''


def _source_parts(prompt):
    start = 'Original C program (context only):\n'
    end = '\nInitial Require state:'
    if not prompt.startswith(start) or end not in prompt:
        return None, prompt
    source, tail = prompt[len(start):].split(end, 1)
    # Preserve the original line numbers, while omitting blank source lines.
    source = '\n'.join(line.rstrip() for line in source.splitlines()
                       if line.strip() and ('|' not in line or line.split('|', 1)[1].strip()))
    return source, 'Initial Require state:' + tail


def render_prompt(boundary, paths):
    parts = [_source_parts(path['payload']['prompt']) for path in paths]
    sources = [source for source, _ in parts]
    shared = sources[0] is not None and all(source == sources[0] for source in sources)
    blocks = ['Semantic boundary: ' + json.dumps(boundary, sort_keys=True)]
    if shared:
        blocks += ['Shared original C source (context only):\n' + sources[0]]
    for path, (_, tail) in zip(paths, parts):
        payload = path['payload']
        blocks.append('Independent path: ' + json.dumps({
            'path_id': payload['path_id'], 'input_sha256': path['input_sha256']}, sort_keys=True))
        if payload.get('allow_branch_closure'):
            blocks.append('Branch closure is available for this recorded current path.')
        blocks.append(tail if shared else payload['prompt'])
        blocks.append('End independent path.')
    return '\n\n'.join(blocks)


def boundary_request(boundary, paths):
    """Freeze an ordered list of already bound path requests into one query."""
    payload = {'kind': 'boundary', 'boundary': deepcopy(boundary),
               'paths': deepcopy(paths), 'prompt': render_prompt(boundary, paths) if paths else ''}
    request = {'schema': REQUEST_SCHEMA, 'request_id': uuid.uuid4().hex,
               'input_sha256': content_hash(payload), 'payload': payload}
    return validate_boundary_request(request)


def native_boundary_request(env):
    """Native code supplies path payloads; the bridge binds their envelopes."""
    inline = env.get('QCP_HYBRID_NL_BOUNDARY')
    path = env.get('QCP_HYBRID_NL_BOUNDARY_FILE')
    if bool(inline) == bool(path):
        raise ValueError('Supply exactly one native boundary input')
    # Boundary bundles can exceed the operating system's per-environment-value
    # limit. Native execution owns the immutable input file for the whole call.
    description = json.loads(Path(path).read_text() if path else inline)
    if not isinstance(description, dict) or set(description) != {'boundary', 'paths'}:
        raise ValueError('Invalid native boundary description')
    if not isinstance(description['paths'], list):
        raise ValueError('Boundary paths must be an array')
    paths = []
    for payload in description['paths']:
        path = {'schema': PATH_REQUEST_SCHEMA, 'request_id': uuid.uuid4().hex,
                'input_sha256': content_hash(payload), 'payload': payload}
        validate_request(path)
        paths.append(path)
    return boundary_request(description['boundary'], paths)


def validate_boundary_request(request):
    if (not isinstance(request, dict)
            or set(request) != {'schema', 'request_id', 'input_sha256', 'payload'}
            or request['schema'] != REQUEST_SCHEMA
            or not isinstance(request['request_id'], str)
            or not re.fullmatch(r'[0-9a-f]{32}', request['request_id'])):
        raise ValueError('Invalid boundary request envelope')
    payload = request['payload']
    if (not isinstance(payload, dict) or set(payload) != {'kind', 'boundary', 'paths', 'prompt'}
            or payload['kind'] != 'boundary' or not isinstance(payload['prompt'], str)):
        raise ValueError('Invalid boundary payload')
    boundary = payload['boundary']
    if (not isinstance(boundary, dict)
            or set(boundary) != {'kind', 'source_file', 'source_line', 'source_column'}
            or not isinstance(boundary['kind'], str) or boundary['kind'] not in BOUNDARIES
            or not isinstance(boundary['source_file'], str) or not boundary['source_file']
            or type(boundary['source_line']) is not int or boundary['source_line'] < 1
            or type(boundary['source_column']) is not int or boundary['source_column'] < 0):
        raise ValueError('Invalid semantic boundary identity')
    paths = payload['paths']
    if not isinstance(paths, list) or not paths:
        raise ValueError('A boundary needs at least one path')
    identities, paths_seen = set(), set()
    for path in paths:
        if not isinstance(path, dict) or path.get('schema') != PATH_REQUEST_SCHEMA:
            raise ValueError('Boundary children must be path requests, never nested batches')
        validate_request(path)
        part = path['payload']
        ident = part['path_id']
        if not ident or ident in paths_seen:
            raise ValueError('Boundary path IDs must be nonempty and unique')
        paths_seen.add(ident)
        if part['policy'] != 'boundary':
            raise ValueError('Boundary arrivals require the boundary scheduling policy')
        if part['source_file'] != boundary['source_file']:
            raise ValueError('Boundary source and path source differ')
        identities.add(tuple(part.get(k, '') for k in (
            'analysis_id', 'source_sha256', 'engine_sha256', 'input_snapshot_sha256', 'pending_mode')))
    if len(identities) != 1:
        raise ValueError('Boundary arrivals belong to different analyses, inputs or resource policies')
    if payload['prompt'] != render_prompt(boundary, paths):
        raise ValueError('Boundary prompt does not match its path-local inputs')
    if request['input_sha256'] != content_hash(payload):
        raise ValueError('Boundary request digest mismatch')
    return request


def validate_boundary_patch(request, value):
    validate_boundary_request(request)
    if not isinstance(value, dict) or set(value) != {'paths'} or not isinstance(value['paths'], list):
        raise ValueError('Expected exactly one paths array in a boundary reply')
    inputs = {path['payload']['path_id']: path for path in request['payload']['paths']}
    if len(value['paths']) != len(inputs):
        raise ValueError('Boundary reply must cover every requested path exactly once')
    normalized = {}
    for reply in value['paths']:
        if not isinstance(reply, dict) or set(reply) - {'prune'} != {'path_id', 'input_sha256', 'patch'}:
            raise ValueError('Invalid boundary path reply')
        ident = reply['path_id']
        if not isinstance(ident, str) or ident not in inputs or ident in normalized:
            raise ValueError('Unknown or repeated boundary path')
        path = inputs[ident]
        if reply['input_sha256'] != path['input_sha256']:
            raise ValueError('Boundary path reply belongs to another input')
        if 'prune' in reply and (reply['prune'] is not True or
                                 not path['payload'].get('allow_branch_closure')):
            raise ValueError('Closure was not authorized for this arrival')
        patch = validate_nl_updates(reply['patch'], path['payload']['prompt'])
        normalized[ident] = {**reply, 'patch': patch}
    # Commit order follows the native arrivals, never model response order.
    return {'paths': [normalized[ident] for ident in inputs]}


BRANCH_REVIEW_SCHEMA = {
    'type': 'object',
    'properties': {
        'decision': {'type': 'string', 'enum': ['keep', 'candidate', 'conflict']},
        'guard': {'type': 'string'},
        'formal_facts': {'type': 'array', 'items': {'type': 'string'}},
        'nl_facts': {'type': 'array', 'items': {'type': 'string'}},
    },
    'required': ['decision', 'guard', 'formal_facts', 'nl_facts'],
    'additionalProperties': False,
}


def output_schema(request, *, branch_review=False):
    paths = request['payload']['paths']
    schema = {'type': 'object', 'properties': {'paths': {
        'type': 'array', 'minItems': len(paths), 'maxItems': len(paths),
        'items': {'type': 'object', 'properties': {
            'path_id': {'type': 'string', 'enum': [p['payload']['path_id'] for p in paths]},
            'input_sha256': {'type': 'string', 'enum': list(dict.fromkeys(p['input_sha256'] for p in paths))},
            'patch': deepcopy(UPDATE_DELTA_SCHEMA)},
            'required': ['path_id', 'input_sha256', 'patch'], 'additionalProperties': False}}},
        'required': ['paths'], 'additionalProperties': False}
    if branch_review:
        items = schema['properties']['paths']['items']
        items['properties']['branch_review'] = deepcopy(BRANCH_REVIEW_SCHEMA)
        items['required'].append('branch_review')
    return schema


def separate_branch_reviews(answer, request):
    """Split untrusted diagnostic text from the native patch before validation."""
    if not isinstance(answer, dict) or not isinstance(answer.get('paths'), list):
        return answer, []
    eligible = {(p['payload']['path_id'], p['input_sha256'])
                for p in request['payload']['paths'] if p['payload'].get('allow_branch_closure')}
    paths, reviews = [], []
    for entry in answer['paths']:
        if not isinstance(entry, dict):
            paths.append(entry)
            continue
        entry = dict(entry)
        entry.pop('prune', None)
        review = entry.pop('branch_review', None)
        paths.append(entry)
        if not isinstance(review, dict) or set(review) != set(BRANCH_REVIEW_SCHEMA['required']):
            continue
        if review['decision'] not in ('keep', 'candidate', 'conflict'):
            continue
        if not isinstance(review['guard'], str) or len(review['guard']) > 1024:
            continue
        if any(not isinstance(review[key], list) or len(review[key]) > 16 or
               any(not isinstance(fact, str) or len(fact) > 1024 for fact in review[key])
               for key in ('formal_facts', 'nl_facts')):
            continue
        if review['decision'] != 'keep' and not (
                review['guard'].strip() and (review['formal_facts'] or review['nl_facts'])):
            continue
        reviews.append({'path_id': entry.get('path_id'),
                        'input_sha256': entry.get('input_sha256'), **review})
        if (review['decision'] == 'candidate'
                and isinstance(entry.get('path_id'), str) and isinstance(entry.get('input_sha256'), str)
                and (entry['path_id'], entry['input_sha256']) in eligible):
            entry['prune'] = True
    return {**answer, 'paths': paths}, reviews


def validate_block(payload):
    """Validate an ordered native trace; branches never share NL premises."""
    from hybrid_update_protocol import _update_prompt_part
    block = payload['block']
    if (payload['policy'] != 'boundary' or not isinstance(block, dict)
            or set(block) != {'schema', 'entry', 'events'}
            or block['schema'] != 'qcp.symbolic-block.v1'
            or not isinstance(block['entry'], dict)
            or not isinstance(block['events'], list) or not block['events']):
        raise ValueError('Invalid symbolic boundary block')
    entry_nl = block['entry'].get('NL')
    if not isinstance(entry_nl, list) or '\n'.join(entry_nl) != payload['input_nl']:
        raise ValueError('Block entry NL differs from the bound input')
    rendered = _update_prompt_part(payload['prompt'],
        'Ordered symbolic block (trusted execution events):', '\nOnly entry.NL')
    if not rendered or json.loads(rendered) != block:
        raise ValueError('Block trace differs from native rendering')
    previous = block['entry']
    fields = {'index', 'code', 'file', 'line', 'column', 'pre', 'post'}
    for index, event in enumerate(block['events']):
        if (not isinstance(event, dict) or set(event) != fields
                or type(event['index']) is not int or event['index'] != index
                or not isinstance(event['code'], str) or not event['code']
                or not isinstance(event['file'], str)
                or type(event['line']) is not int or event['line'] < 0
                or type(event['column']) is not int or event['column'] < 0
                or event['pre'] != previous or not isinstance(event['post'], dict)):
            raise ValueError('Invalid or disconnected block event')
        if event['post'].get('NL'):
            raise ValueError('Intermediate block NL cannot become a premise')
        previous = event['post']
    if previous.get('path_id') != payload['path_id']:
        raise ValueError('Block final path differs from its bound arrival')
