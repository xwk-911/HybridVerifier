"""Read-only caller observations after checked constant-return callee edits.

No native state is restored or resumed. Old state/VC identifiers retain their
observation provenance. The current complete prepass supplies the current proof
dependency graph. Source/native projection adequacy remains an explicit frontend
interface, just as ordinary point caching depends on native extraction.
"""
from contextlib import contextmanager
import copy
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
import time

import input_snapshot
from hybrid_update_protocol import content_hash
import point_cache
from source_body_dependencies import _offset, _body_span
from program_structure import ControlGraph

SCHEMA = 'qcp.callee-body-result-reuse.v1'
BODY = re.compile(rb'\{\s*return\s+(?P<value>0|[1-9][0-9]*)\s*;\s*\}\Z')
LIMIT = 32


def _json(path):
    with input_snapshot.regular_input(path) as stream:
        return json.load(stream)


def _remaining(cache):
    if cache.deadline is not None and time.monotonic() >= cache.deadline:
        raise TimeoutError('Callee body reuse exceeded query deadline')


def identity(binding):
    value = copy.deepcopy(binding)
    for key in ('sha256', 'bytes'):
        value['source'].pop(key)
    return content_hash(value)


@contextmanager
def _lock(cache, key):
    import fcntl
    with (cache.root / 'locks' / ('callee-bodies-' + key + '.lock')).open('a+b') as stream:
        while True:
            _remaining(cache)
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                time.sleep(.005)
        try:
            yield
        finally:
            fcntl.flock(stream, fcntl.LOCK_UN)


def _index(cache, key):
    path = cache.root / 'callee-body-contexts' / (key + '.json')
    try:
        value = _json(path)
        if (not isinstance(value, dict) or value.get('schema') != SCHEMA
                or value.get('identity') != key or not isinstance(value.get('entries'), list)
                or len(value['entries']) > LIMIT):
            raise ValueError('Invalid callee body candidate index')
        entries = value['entries']
        if any(not isinstance(e, dict) or set(e) != {'key','entry_sha256'}
                or any(not isinstance(v, str) or re.fullmatch('[0-9a-f]{64}', v) is None
                       for v in e.values()) for e in entries):
            raise ValueError('Invalid callee body candidate identity')
        return path, entries
    except (OSError, ValueError):
        return path, []


def register(cache, receipt):
    """Index only a freshly stored ordinary function-entry observation."""
    if not receipt.get('stored'):
        return
    key = identity(cache.binding)
    with _lock(cache, key):
        path, entries = _index(cache, key)
        entries = [e for e in entries if e['key'] != cache.key]
        entries.append(dict(key=cache.key, entry_sha256=receipt['entry_sha256']))
        path.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', prefix='.callee-bodies-', dir=path.parent,
                                         delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(dict(schema=SCHEMA, identity=key, entries=entries[-LIMIT:]), stream)
        try:
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def _source(folder, inventory, source):
    entry = next(e for e in inventory['files'] if e['path'] == str(source))
    if Path(entry['snapshot']).name != entry['snapshot']:
        raise ValueError('Invalid captured source layout')
    with input_snapshot.regular_input(folder / entry['snapshot']) as stream:
        raw = stream.read(entry['bytes'] + 1)
    if len(raw) != entry['bytes'] or hashlib.sha256(raw).hexdigest() != entry['sha256']:
        raise ValueError('Captured callee source bytes changed')
    return raw


def projection(raw, structure, source, selected):
    if (not isinstance(structure, dict) or structure.get('schema') != 'qcp.program-structure.v1'
            or structure.get('complete_translation_unit') is not True
            or structure.get('analysis_mode') != 'syntax_only'
            or structure.get('proof_status') != 'not_claimed'):
        raise ValueError('Complete syntax-only structure required')
    # No preprocessing, physical-line remapping or token splicing is admitted.
    if b'#' in raw or b'\\\n' in raw or b'\\\r\n' in raw or b'??' in raw:
        raise ValueError('Preprocessor-dependent caller unit requires native execution')
    normalized = copy.deepcopy(structure)
    ranges, bodies, names = [], {}, set()
    for function in normalized['functions']:
        ControlGraph(function)
        name = function['name']
        if name in names:
            raise ValueError('Ambiguous function inventory')
        names.add(name)
        if name == selected:
            continue
        root = next(n for n in function['nodes'] if n['id'] == function['root'])
        start, end = root.get('start') or {}, root.get('end') or {}
        if start.get('file') != str(source) or end.get('file') != str(source):
            continue
        try:
            opening, close = _body_span(raw, _offset(raw,start), _offset(raw,end))
        except (ValueError, KeyError):
            continue
        match = BODY.fullmatch(raw[opening:close])
        if match is None or int(match['value']) > 2147483647:
            continue
        returns = [n for n in function['nodes'] if n['kind'] == 'return']
        if len(returns) != 1:
            continue
        statement = returns[0]['statement']
        if statement['calls'] or statement['text'] != '(ps type 5): return ' + match['value'].decode() + ';\n':
            continue
        begin, finish = opening + match.start('value'), opening + match.end('value')
        ranges.append((begin, finish))
        bodies[name] = dict(start=begin, end=finish, value=match['value'].decode())
        statement['text'] = '(ps type 5): return QCP_CALLEE_BODY_INT;\n'
    if selected not in names:
        raise ValueError('Selected function is absent')
    ranges.sort()
    if any(a[1] > b[0] for a,b in zip(ranges,ranges[1:])):
        raise ValueError('Overlapping callee body ranges')
    masked = raw
    for start,end in reversed(ranges):
        masked = masked[:start] + b'QCP_CALLEE_BODY_INT' + masked[end:]
    return dict(source_sha256=hashlib.sha256(masked).hexdigest(),
                structure_sha256=content_hash(normalized), bodies=bodies)


def _inventory_shape(inventory, source):
    value = copy.deepcopy(inventory)
    value.pop('sha256')
    for item in value['files']:
        if item['path'] == str(source):
            item.pop('sha256')
            item.pop('bytes')
    return value


def _has_pending(value):
    if isinstance(value, dict):
        return (bool(value.get('PENDING_HEAP')) or bool(value.get('PENDING_EFFECTS'))
                or bool(value.get('pending_barrier')) or any(_has_pending(v) for v in value.values()))
    return isinstance(value, list) and any(_has_pending(v) for v in value)


def load(cache, structure, folder, inventory, source, selected, implementations=False, unexecuted_literals=False):
    receipt = dict(schema=SCHEMA, status='miss', native_state_restored=False,
                   proof_status='not_claimed', failures=[])
    projector=projection
    if implementations:
        from callee_interface_projection import project as projector, POLICY
        if cache.binding['provider'] is not None and cache.binding['updater_dependencies'].get('request_semantics')!=POLICY:
            raise ValueError('General callee implementation reuse requires '+POLICY)
    archive_name='callee-reuse-origin'
    if unexecuted_literals:
        import unexecuted_literal_reuse as prefix
        if cache.binding['provider'] is not None and cache.binding['updater_dependencies'].get('request_semantics')!=prefix.POLICY:
            raise ValueError('Unexecuted literal reuse requires '+prefix.POLICY)
        prefix.physical_inputs(folder,inventory)
        projector=lambda raw,tree,path,name:prefix.project(raw,tree,path,name,cache.binding['selection'])
        receipt['schema']=prefix.SCHEMA;archive_name='unexecuted-literal-origin'
    current = projector(_source(folder,inventory,source), structure, source, selected)
    key = identity(cache.binding)
    with _lock(cache,key):
        _, entries = _index(cache,key)
        for candidate in reversed(entries):
            _remaining(cache)
            if candidate['key'] == cache.key:
                continue
            try:
                entry = cache.root / 'entries' / candidate['key']
                metadata = _json(entry / 'entry.json')
                if (not isinstance(metadata,dict) or metadata.get('schema') != point_cache.SCHEMA
                        or metadata.get('key') != candidate['key']
                        or metadata.get('entry_sha256') != candidate['entry_sha256']
                        or metadata['entry_sha256'] != content_hash({k:v for k,v in metadata.items() if k != 'entry_sha256'})
                        or content_hash(metadata['binding']) != candidate['key']
                        or identity(metadata['binding']) != key):
                    raise ValueError('Candidate binding changed')
                artifacts = entry / 'artifacts'
                if point_cache._files(artifacts) != metadata['files']:
                    raise ValueError('Candidate artifacts changed')
                old_inventory = _json(artifacts / 'input-snapshot.json')
                if old_inventory.pop('directory') != 'inputs-cache':
                    raise ValueError('Candidate snapshot layout changed')
                old_folder = artifacts / 'inputs-cache'
                if (input_snapshot.inventory(old_folder) != old_inventory
                        or _inventory_shape(old_inventory,source) != _inventory_shape(inventory,source)):
                    raise ValueError('Other native files or lookup identities changed')
                old_result = _json(artifacts / 'result.json')
                old_native = _json(artifacts / 'native-result.json')
                if (not point_cache._valid_result(old_result,old_native)
                        or not point_cache._valid_structure(old_result,artifacts)
                        or old_result.get('callee_body_reuse',{}).get('status') == 'hit'
                        or old_result.get('unexecuted_literal_reuse',{}).get('status') == 'hit'
                        or old_result.get('continuation',{}).get('status') == 'resumed'):
                    raise ValueError('Candidate is not an ordinary complete observation')
                if (_has_pending(old_result['states']) or any(vc.get('used_by') == 'FrameRetention'
                        for vc in old_result['dependencies'])):
                    raise ValueError('Versioned pending/retention observations require native execution')
                if unexecuted_literals:prefix.physical_inputs(old_folder,old_inventory)
                before = projector(_source(old_folder,old_inventory,source),
                    _json(artifacts / 'structure.json'), source, selected)
                if (before['source_sha256'] != current['source_sha256']
                        or before['structure_sha256'] != current['structure_sha256']
                        or set(before['bodies']) != set(current['bodies'])):
                    raise ValueError('Caller, interface or nonliteral structure changed')
                edits = [dict(callee=name, before=before['bodies'][name], current=current['bodies'][name])
                    for name in before['bodies'] if (before['bodies'][name]['value'] != current['bodies'][name]['value'] if unexecuted_literals
                    else before['bodies'][name] != current['bodies'][name])]
                if not edits or (not implementations and not unexecuted_literals and any(e['before']['start'] != e['current']['start']
                        or e['before']['end'] != e['current']['end'] for e in edits)):
                    raise ValueError('No permitted projected edit')
                if unexecuted_literals:
                    edits=[dict(function=selected,node=int(e['callee']),before=e['before'],current=e['current']) for e in edits]
                with tempfile.TemporaryDirectory(prefix='.callee-reuse-',dir=cache.output) as temporary:
                    copied = Path(temporary) / 'origin'
                    shutil.copytree(artifacts,copied)
                    if (point_cache._files(copied) != metadata['files']
                            or input_snapshot.changes(folder,inventory) or cache.make_binding() != cache.binding):
                        raise ValueError('Reuse inputs changed during copy')
                    # Keep source-bound original states, requests and VCs together.
                    # None is deserialized into a native process or rebound for an updater.
                    copied.replace(cache.output / archive_name)
                origin = cache.output / archive_name
                for name in ('native-result.json','states.jsonl','execution.txt','stderr.log'):
                    shutil.copy2(origin / name,cache.output / name)
                return {**receipt, 'status':'hit', 'reason':'checked_irrelevant_literal_edit' if unexecuted_literals else 'checked_contract_context_implementation_edit' if implementations else 'checked_constant_return_callee_edit',
                    'origin_entry_sha256':metadata['entry_sha256'], 'origin_key':candidate['key'],
                    'origin_source_sha256':old_result['source_sha256'],
                    'origin_input_snapshot_sha256':old_inventory['sha256'],
                    'current_source_sha256':cache.binding['source']['sha256'],
                    'current_input_snapshot_sha256':inventory['sha256'], 'edits':edits,
                    'projection':{k:v for k,v in current.items() if k not in ('bodies','text','ranges')},
                    'states_and_vcs_rebound':False, 'origin':archive_name,
                    'continuation_available':False,
                    'assumptions':(['Native CFG/physical literal projection covers every target-reaching prefix, including backedges and transfers',
                        'Current contracts/models and all original VCs remain required; no prefix proof is discharged'] if unexecuted_literals else
                        [('Native contract-context body projection preserves the abstract caller context' if implementations else 'Native frontend constant-return projection preserves the abstract caller context'),
                        'Current declared callee contracts; their implementation bodies remain unproved'])}
            except (OSError,ValueError,KeyError,TypeError,StopIteration) as exc:
                receipt['failures'].append(dict(key=candidate['key'],reason=str(exc)))
    receipt['reason'] = 'no_matching_caller_observation'
    return receipt
