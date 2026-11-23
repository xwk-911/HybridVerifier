"""Check native proof-debt references; this never checks or discharges a VC.

Task scopes remain independent, including copied prefix receipts. Legacy
bridge-only exports are reported explicitly; no missing semantic edge can be
inferred merely from the absence of a declared reference.
"""
from __future__ import annotations

from collections import defaultdict
import json
import re

SCHEMA = 'qcp.proof-dependency-graph.v1'
_O = re.compile(r'O[0-9a-f]{16}\Z')
_B = re.compile(r'B[0-9a-f]{16}\Z')
_VERDICT_FIELDS = {'nl_support', 'checker_prompt', 'checker_response', 'checker_reason',
                   'decision_source', 'resolution', 'checked_input', 'explicit_annotation'}


def audit(raw):
    """Return a deterministic structural report without changing any receipt."""
    errors = []
    error_count = 0
    def error(kind, **details):
        nonlocal error_count
        error_count += 1
        if len(errors) < 32:
            errors.append(dict(kind=kind, **details))

    groups = defaultdict(list)
    manuals = []
    modern = False
    def scope(row, index):
        value = row.get('task_id')
        if value is None:
            return ''
        if not isinstance(value, str) or not value:
            error('invalid_task_scope', index=index)
            return None
        return value

    if not isinstance(raw, dict):
        error('invalid_native_result')
        raw = {}
    hybrid = raw.get('hybrid_verification')
    if hybrid is None:
        hybrid = {}
    if not isinstance(hybrid, dict):
        error('invalid_hybrid_ledger')
        hybrid = {}
    receipts = hybrid.get('HybridObligation')
    if receipts is None:
        receipts = []
    if not isinstance(receipts, list):
        error('invalid_obligation_list')
        receipts = []
    for index, row in enumerate(receipts):
        if not isinstance(row, dict):
            error('invalid_obligation', index=index)
            continue
        modern |= row.get('proof_id') is not None
        key = scope(row, index)
        if key is not None:
            groups[key].append((index, row))
    native_manuals = raw.get('manual_obligations')
    if native_manuals is None:
        native_manuals = []
    if not isinstance(native_manuals, list):
        error('invalid_manual_obligation_list')
        native_manuals = []
    for index, row in enumerate(native_manuals):
        if not isinstance(row, dict):
            error('invalid_manual_obligation', index=index)
            continue
        key = scope(row, index)
        if key is not None:
            groups.setdefault(key, [])
            manuals.append((key, index, row))

    summaries = []
    for key, rows in sorted(groups.items()):
        nodes = {}
        aliases = defaultdict(set)
        duplicate_receipts = unidentified = 0
        for index, row in rows:
            proof, bridge = row.get('proof_id'), row.get('bridge_id')
            if proof is not None and (not isinstance(proof, str) or not _O.fullmatch(proof)):
                error('invalid_proof_id', task_id=key, index=index)
                continue
            if bridge is not None and (not isinstance(bridge, str) or not _B.fullmatch(bridge)):
                error('invalid_bridge_id', task_id=key, index=index)
                continue
            if modern and proof is None:
                error('missing_proof_id', task_id=key, index=index)
            dependencies = row.get('depends_on', [])
            if not isinstance(dependencies, list) or any(
                    not isinstance(d, str) or not (_O.fullmatch(d) or _B.fullmatch(d))
                    for d in dependencies):
                error('invalid_dependency_list', task_id=key, index=index)
                continue
            if len(set(dependencies)) != len(dependencies):
                error('duplicate_dependency_reference', task_id=key, index=index)
            ident = proof or bridge
            if ident is None:
                unidentified += 1
                # Old check-NL exports have no public identity. Keep their
                # outgoing references, with a diagnostic local owner only.
                ident = 'legacy:' + str(index)
            frozen = {k: v for k, v in row.items()
                      if k not in _VERDICT_FIELDS | {'task_id', 'depends_on'}}
            signature = json.dumps(frozen, sort_keys=True, ensure_ascii=False)
            edges = set(dependencies)
            if ident in nodes:
                if nodes[ident]['signature'] != signature or nodes[ident]['references'] != edges:
                    error('conflicting_identity', task_id=key, identity=ident, index=index)
                else:
                    duplicate_receipts += 1
            else:
                nodes[ident] = dict(signature=signature, references=edges)
            for name in (proof, bridge):
                if name:
                    aliases[name].add(ident)
        for alias, owners in sorted(aliases.items()):
            if len(owners) > 1:
                error('ambiguous_alias', task_id=key, identity=alias)

        def resolve(reference, owner):
            targets = aliases.get(reference, set())
            if not targets:
                error('missing_reference', task_id=key, identity=owner, reference=reference)
            return targets

        graph = {ident: set().union(*(resolve(ref, ident) for ref in sorted(node['references'])))
                 for ident, node in nodes.items()}
        for task, index, row in manuals:
            if task != key:
                continue
            covered, reference = row.get('covered_by_hybrid'), row.get('covering_obligation')
            if covered is True and not reference:
                error('unbound_manual_coverage', task_id=key, index=index)
            if reference is not None:
                if not isinstance(reference, str) or not (_B.fullmatch(reference) or _O.fullmatch(reference)):
                    error('invalid_manual_coverage_reference', task_id=key, index=index)
                else:
                    resolve(reference, 'manual:' + str(index))

        # Iterative DFS permits large ledgers without Python recursion limits.
        color = {}
        cycle = None
        for root in sorted(graph):
            if color.get(root):
                continue
            color[root] = 1
            stack = [(root, iter(sorted(graph[root])))]
            while stack and cycle is None:
                current, children = stack[-1]
                child = next(children, None)
                if child is None:
                    color[current] = 2
                    stack.pop()
                elif color.get(child) == 1:
                    cycle = [n for n, _ in stack] + [child]
                elif not color.get(child):
                    color[child] = 1
                    stack.append((child, iter(sorted(graph[child]))))
            if cycle is not None:
                error('cycle', task_id=key, identities=cycle[-32:])
                break
        summaries.append(dict(task_id=key or None, receipts=len(rows), nodes=len(nodes),
                              duplicate_receipts=duplicate_receipts, unidentified=unidentified,
                              edges=sum(len(edges) for edges in graph.values())))
    return dict(schema=SCHEMA, valid=error_count == 0,
                identity_mode='native_frozen' if modern else 'legacy_bridge_only' if receipts else 'empty',
                scopes=summaries, errors=errors, error_count=error_count,
                errors_truncated=error_count > len(errors), proof_status='not_claimed',
                scope='Declared proof references only; no semantic dependency completeness or proof validity claim.')
