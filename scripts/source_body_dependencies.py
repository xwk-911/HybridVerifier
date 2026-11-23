"""Discover versioned, transitive body-proof debt from frozen native inputs.

These versions never authorize state reuse or discharge a contract. Ordinary
source/CFG dependencies remain strict. This supplies the dependency graph needed
before same-translation-unit edits can safely reuse an abstract caller.
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time

from hybrid_update_protocol import content_hash
import input_snapshot
from program_structure import ControlGraph

SCHEMA = 'qcp.source-body-proof-dependencies.v2'


def _without_locations(value):
    if isinstance(value, dict):
        return {k: _without_locations(v) for k, v in value.items()
                if k not in {'start', 'end', 'location'}}
    if isinstance(value, list):
        return [_without_locations(v) for v in value]
    return value


def _offset(raw, location):
    line, column = location.get('line'), location.get('column')
    if type(line) is not int or type(column) is not int or line < 1 or column < 0:
        raise ValueError('Invalid native source location')
    lines = raw.splitlines(keepends=True)
    if line > len(lines) or column > len(lines[line - 1].rstrip(b'\r\n')):
        raise ValueError('Native location is outside the frozen source')
    return sum(map(len, lines[:line - 1])) + column


def _body_span(raw, start, end):
    """Find the brace paired with the native function's terminal closing brace.

    Only a source fingerprint uses this lexical decomposition. Line remapping,
    macros, splices and unsupported delimiters fall back to a whole-file version;
    a source range is never evidence that the native frontend is noninterfering.
    """
    if not 0 <= start < end <= len(raw) or raw[end - 1:end] != b'}':
        raise ValueError('No direct terminal function brace')
    text = raw[start:end]
    if b'\\\n' in text or b'\\\r\n' in text or b'??' in text:
        raise ValueError('Spliced/trigraph source requires a conservative version')
    stack = []
    index = start
    while index < end:
        if raw.startswith(b'/*', index):
            close = raw.find(b'*/', index + 2, end)
            if close < 0:
                raise ValueError('Unterminated source comment')
            index = close + 2
        elif raw.startswith(b'//', index):
            close = raw.find(b'\n', index + 2, end)
            index = end if close < 0 else close + 1
        elif raw[index] in (34, 39):
            quote = raw[index]
            index += 1
            while index < end and raw[index] != quote:
                index += 2 if raw[index] == 92 else 1
            if index >= end:
                raise ValueError('Unterminated source literal')
            index += 1
        elif raw[index] == 35:
            raise ValueError('Preprocessor-dependent function source')
        else:
            token = raw[index]
            if token == 123:
                stack.append(index)
            elif token == 125:
                if not stack:
                    raise ValueError('Unbalanced source braces')
                opening = stack.pop()
                if index == end - 1:
                    if stack:
                        raise ValueError('Function brace has a nonlocal parent')
                    return opening, end
            index += 1
    raise ValueError('No matched native function body')


class FrozenBodies:
    def __init__(self, structure, folder, inventory, cwd, registry=None):
        if (structure.get('schema') != 'qcp.program-structure.v1'
                or structure.get('complete_translation_unit') is not True
                or structure.get('analysis_mode') != 'syntax_only'):
            raise ValueError('Complete native syntax inventory is required')
        self.functions = {}
        for function in structure['functions']:
            name = function['name']
            if not isinstance(name, str) or name in self.functions:
                raise ValueError('Ambiguous native function definition')
            ControlGraph(function)  # Validate ownership, all nodes and transfers.
            self.functions[name] = function
        self.folder, self.inventory, self.cwd = folder, inventory, cwd
        self.files = {entry['path']: entry for entry in inventory['files']}
        self.lookups = {entry['requested']: entry['resolved'] for entry in inventory.get('lookups', [])
                        if entry.get('operation', 'open') == 'open'}
        self.raw = {}
        self.registry = (registry or {}).get('functions', {})

    def source(self, location):
        name = location.get('file')
        if not isinstance(name, str):
            return None, None
        requested = Path(name)
        if not requested.is_absolute():
            requested = self.cwd / requested
        requested = str(requested)
        canonical = requested if requested in self.files else self.lookups.get(requested)
        entry = self.files.get(canonical)
        if entry is None:
            return None, None
        if canonical not in self.raw:
            name = entry['snapshot']
            if Path(name).name != name:
                raise ValueError('Frozen source snapshot must be a direct file')
            with input_snapshot.regular_input(self.folder / name) as stream:
                raw = stream.read(entry['bytes'] + 1)
            if len(raw) != entry['bytes'] or hashlib.sha256(raw).hexdigest() != entry['sha256']:
                raise ValueError('Frozen implementation bytes changed')
            self.raw[canonical] = raw
        return entry, self.raw[canonical]

    def version(self, name):
        function = self.functions.get(name)
        if function is None:
            if name in self.registry:
                entry = self.registry[name]
                present = all(v['sha256'] is not None for v in entry['implementation'])
                return dict(callee=name, status='external_implementation_not_checked' if present else 'implementation_missing',
                            proof_valid=False, implementation=entry['implementation'], receipts=entry['receipts'],
                            own_version_sha256=content_hash(entry))
            return dict(callee=name, status='definition_not_in_translation_unit',
                        proof_valid=False, own_version_sha256=None)
        root = next(node for node in function['nodes'] if node['id'] == function['root'])
        entry, raw = self.source(root.get('start') or {})
        row = dict(callee=name, status='not_checked', proof_valid=False,
                   body_structure_sha256=content_hash(_without_locations(function)),
                   source_file=entry['path'] if entry else None,
                   source_file_sha256=entry['sha256'] if entry else None,
                   declaration_source_sha256=None, body_source_sha256=None,
                   range_status='unavailable', source_range=None)
        try:
            if raw is None or (root.get('end') or {}).get('file') != (root.get('start') or {}).get('file'):
                raise ValueError('Function has no single frozen physical source range')
            start, end = _offset(raw, root['start']), _offset(raw, root['end'])
            opening, close = _body_span(raw, start, end)
            row.update(declaration_source_sha256=hashlib.sha256(raw[start:opening]).hexdigest(),
                       body_source_sha256=hashlib.sha256(raw[opening:close]).hexdigest(),
                       range_status='direct_frozen_source',
                       source_range=dict(start=start, body_start=opening, end=close))
        except (ValueError, KeyError) as exc:
            row.update(range_status='conservative_file_and_structure', range_reason=str(exc))
        # Other functions' body bytes affect captured_context_sha256 separately.
        # If a precise range is unavailable, keep the whole file in this version.
        row['own_version_sha256'] = content_hash(dict(
            body_structure=row['body_structure_sha256'], declaration=row['declaration_source_sha256'],
            body=row['body_source_sha256'], source=row['source_file'],
            fallback_file=row['source_file_sha256'] if row['body_source_sha256'] is None else None,
            fallback_context=self.inventory['sha256'] if entry is None else None))
        return row

    def calls(self, name):
        function = self.functions.get(name)
        if function is None:
            return [], []
        names, unresolved = set(), []
        for node in function['nodes']:
            for role in ('statement', 'invariant', 'increment'):
                for call in (node.get(role) or {}).get('calls', []):
                    if call.get('evaluation') == 'unevaluated':
                        continue
                    target = call.get('callee')
                    if isinstance(target, str):
                        names.add(target)
                    if not isinstance(target, str) or call.get('binding_role') != 'direct_function':
                        unresolved.append(dict(caller=name, node=node['id'], role=role,
                                               call=call, status='dynamic_or_unresolved_name_binding'))
        return sorted(names), unresolved


def discover(result, structure, folder, inventory, cwd, registry=None, initial=None, external=None):
    bodies = FrozenBodies(structure, folder, inventory, cwd, registry)
    units = {'': bodies}
    # Node identities include the defining TU. Two private helpers with the same
    # spelling cannot share a body version or acquire each other's descendants.
    def body_key(unit, name):
        return 'body:' + unit + ':' + name if unit else name

    def target(unit, name):
        if name in units[unit].functions:
            return body_key(unit, name), unit, name, False
        return ('interface:' + unit + ':' + name if unit else name), unit, name, True

    def implementation_units(name):
        candidates = []
        entry = (registry or {}).get('functions', {}).get(name, {})
        if external is None:
            return candidates
        for item in entry.get('implementation', []):
            if Path(item['requested']).suffix.lower() != '.c':
                continue
            profile = external.get(item['requested'])
            if profile is None:
                continue
            unit = profile['unit']
            if unit not in units:
                units[unit] = FrozenBodies(profile['structure'], profile['folder'],
                    profile['inventory'], profile['cwd'], registry)
            if name in units[unit].functions:
                candidates.append(target(unit, name))
        return sorted(set(candidates))

    seeds, unresolved = set(), []
    for dependency in result.get('structural_dependencies', []):
        if dependency.get('kind') != 'callee_body':
            continue
        call = dependency.get('call') or {}
        if isinstance(call.get('callee'), str):
            seeds.add(call['callee'])
        if not isinstance(call.get('callee'), str) or call.get('binding_role') != 'direct_function':
            unresolved.append(dict(caller=result['function'], call=call, status='dynamic_or_unresolved_name_binding'))
    rows, edges = {}, {}
    work = [target('', name) for name in sorted(seeds)]
    while work:
        key, unit, name, interface = work.pop()
        if key in rows:
            continue
        view = units[unit]
        row = view.version(name)
        row.update(callee=key, function_name=name, translation_unit=unit or 'caller',
                   captured_context_sha256=view.inventory['sha256'])
        rows[key] = row
        if interface:
            next_nodes = implementation_units(name)
            unknown = []
            if name in (registry or {}).get('functions', {}):
                # A registry maps names to files; it does not prove linkage or
                # agreement between the caller declaration and implementation.
                unknown.append(dict(caller=key, callee=name,
                    status='external_interface_binding_not_checked',
                    implementation_candidates=[n[0] for n in next_nodes]))
            row['implementation_candidates'] = [n[0] for n in next_nodes]
        else:
            calls, unknown = view.calls(name)
            next_nodes = [target(unit, callee) for callee in calls]
            unknown = [dict(u, caller=key) for u in unknown]
        edges[key] = sorted({n[0] for n in next_nodes})
        unresolved.extend(unknown)
        work.extend(n for n in next_nodes if n[0] not in rows)
    for name, row in rows.items():
        seen, work = set(), [name]
        while work:
            target = work.pop()
            if target in seen:
                continue
            seen.add(target)
            work.extend(edges[target])
        row['transitive_callees'] = sorted(seen - {name})
        row['closure_nodes'] = sorted(seen)
        if name not in seen or any(set(edges[n]) - seen for n in seen):
            raise ValueError('Discovered source call graph is not closed')
        row['observed_graph_closed'] = True
        row['closure_version_sha256'] = content_hash(dict(
            versions={n: rows[n]['own_version_sha256'] for n in sorted(seen)},
            contexts={n: rows[n]['captured_context_sha256'] for n in sorted(seen)},
            edges={n: edges[n] for n in sorted(seen)},
            unresolved=[u for u in unresolved if u['caller'] in seen]))
        current_functions = (registry or {}).get('functions', {})
        initial_functions = (initial or registry or {}).get('functions', {})
        row['proof_inputs_changed_during_query'] = any(
            current_functions.get(rows[n]['function_name']) != initial_functions.get(rows[n]['function_name'])
            for n in seen)
    return dict(schema=SCHEMA, direct_callees=sorted(seeds), functions=rows, edges=edges,
                unresolved_calls=unresolved,
                transitive_call_graph_complete=not unresolved and all(
                    row.get('body_structure_sha256') is not None for row in rows.values()),
                all_contract_bodies_verified=False, proof_status='not_claimed')


def reconcile(result, evidence, previous=None):
    old = (previous or {}).get('functions', {})
    refreshed = copy.deepcopy(result)
    pending, invalidated = [], []
    for name, row in evidence['functions'].items():
        before = old.get(name)
        task = dict(callee=name, status=row['status'], proof_valid=False,
                    own_version_sha256=row['own_version_sha256'],
                    closure_version_sha256=row['closure_version_sha256'],
                    required_action=('check_current_body_and_transitive_contract_dependencies'
                        if row.get('body_structure_sha256') is not None else
                        'obtain_and_parse_external_body_dependencies_then_check_current_contract'))
        pending.append(task)
        if before is None:
            reason = 'new_dependency'
        elif before.get('declaration_source_sha256') != row.get('declaration_source_sha256'):
            reason = 'declaration_changed'
        elif before.get('own_version_sha256') != row['own_version_sha256']:
            reason = 'implementation_changed'
        elif before.get('closure_version_sha256') != row['closure_version_sha256']:
            reason = 'transitive_implementation_changed'
        elif before.get('captured_context_sha256') != row['captured_context_sha256']:
            reason = 'captured_context_changed'
        else:
            reason = None
        if reason:
            invalidated.append(dict(task, reason=reason))
        elif row.get('proof_inputs_changed_during_query'):
            invalidated.append(dict(task, reason='proof_inputs_changed_during_query'))
    pending.extend(dict(kind='call_target_resolution', proof_valid=False,
        required_action='resolve_call_target_and_check_its_current_contract_body', **unknown)
        for unknown in evidence['unresolved_calls'])
    refreshed['source_implementation_dependencies'] = evidence
    refreshed['source_proof_refresh'] = dict(schema='qcp.source-body-proof-refresh.v2',
        pending=pending, invalidated=invalidated, unresolved_calls=evidence['unresolved_calls'],
        states_changed_by_refresh=False, native_vcs_changed_by_refresh=False, proof_status='not_claimed')
    for dependency in refreshed.get('structural_dependencies', []):
        if dependency.get('kind') == 'callee_body':
            dependency['source_implementation_proof'] = evidence['functions'].get((dependency.get('call') or {}).get('callee'))
    assert refreshed['states'] == result['states'] and refreshed['dependencies'] == result['dependencies']
    return refreshed


@contextmanager
def _lock(cache, identity):
    import fcntl
    with (cache.root / 'locks' / ('source-proof-' + identity + '.lock')).open('a+b') as stream:
        while True:
            if cache.deadline is not None and time.monotonic() >= cache.deadline:
                raise TimeoutError('Source proof dependency lock exceeded the query deadline')
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                time.sleep(.005)
        try:
            yield
        finally:
            fcntl.flock(stream, fcntl.LOCK_UN)


def refresh(result, output, source, cwd, cache=None, *, registry=None, initial=None,
            binary=None, env=None, extra=(), deadline=None):
    if not result.get('structure_complete'):
        return result
    record = json.loads((output / 'input-snapshot.json').read_text())
    directory = record.pop('directory')
    if Path(directory).name != directory:
        raise ValueError('Source proof inventory must be in the query output')
    folder = output / directory
    with input_snapshot.regular_input(output / 'structure.json') as stream:
        structure_bytes = stream.read()
    if hashlib.sha256(structure_bytes).hexdigest() != result.get('structure_sha256'):
        raise ValueError('Native structure observation changed after preflight')
    structure = json.loads(structure_bytes)
    current = registry.snapshot() if registry is not None else None
    external = None
    if binary is not None and (current or {}).get('functions'):
        from external_body_graph import ExternalBodyGraphs
        external = ExternalBodyGraphs(binary, output, cache.root if cache is not None else None,
            deadline if deadline is not None else time.monotonic() + 60, env or os.environ, extra)
    evidence = discover(result, structure, folder, record, cwd, current, initial, external)
    if external is not None:
        evidence['external_body_graphs'] = dict(observations=external.receipts,
            statistics=external.stats, scope='syntax_only_proof_dependencies', proof_valid=False)
    evidence['structure_sha256'] = result['structure_sha256']
    def check_inputs():
        if input_snapshot.changes(folder, record):
            raise ValueError('Source proof inputs changed during publication')
        if registry is not None and registry.snapshot() != current:
            raise ValueError('Proof-only implementation inputs changed during source dependency publication')
        if external is not None and external.changes():
            raise ValueError('External implementation graph inputs changed during source dependency publication')
    if cache is None:
        check_inputs()
        return reconcile(result, evidence, result.get('source_implementation_dependencies'))
    # One ledger per source/selected function, independent of source versions
    # and point-cache keys. Its lock must therefore also have that identity.
    identity = content_hash(dict(source=str(source), function=result['function'],
        **({'registry':str(registry.path)} if registry is not None and registry.path is not None else {})))
    ledger = cache.root / 'source-proof-contexts' / (identity + '.json')
    with _lock(cache, identity):
        previous = None
        try:
            with input_snapshot.regular_input(ledger) as stream:
                previous = json.load(stream)
            if (previous.get('schema') != SCHEMA or previous.get('proof_status') != 'not_claimed'
                    or previous.get('all_contract_bodies_verified') is not False
                    or not isinstance(previous.get('functions'), dict)
                    or any(not isinstance(r, dict) or r.get('proof_valid') is not False
                           for r in previous['functions'].values())):
                previous = None
        except (OSError, ValueError, AttributeError):
            previous = None
        updated = reconcile(result, evidence, previous)
        check_inputs()
        ledger.parent.mkdir(exist_ok=True)
        fd, name = tempfile.mkstemp(prefix='.source-proof-', dir=ledger.parent)
        try:
            with os.fdopen(fd, 'w') as stream:
                json.dump(evidence, stream, ensure_ascii=False, indent=2)
            Path(name).replace(ledger)
        finally:
            Path(name).unlink(missing_ok=True)
    return updated


def unavailable(result, error):
    refreshed = copy.deepcopy(result)
    refreshed['source_implementation_dependencies'] = dict(schema=SCHEMA,
        status='snapshot_unavailable', functions={}, all_contract_bodies_verified=False,
        transitive_call_graph_complete=False, proof_status='not_claimed')
    refreshed['source_proof_refresh'] = dict(schema='qcp.source-body-proof-refresh.v2',
        status='snapshot_unavailable', error=str(error), proof_status='not_claimed',
        pending=[d for d in result.get('structural_dependencies', []) if d.get('kind') == 'callee_body'],
        states_changed_by_refresh=False, native_vcs_changed_by_refresh=False)
    return refreshed
