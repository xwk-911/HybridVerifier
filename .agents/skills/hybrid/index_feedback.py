#!/usr/bin/env python3
"""Lossless navigation for native QCP feedback; no semantic judgments or model calls."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trace_events(path):
    if path is None:
        return []
    lines = path.read_text().splitlines()
    events = []
    pattern = re.compile(r'^=== (\d+) (.*?) function=(.*?) at (.*):(\d+):(\d+) ===$')
    for line, text in enumerate(lines, 1):
        match = pattern.match(text)
        if not match:
            if text.startswith('=== '):
                raise ValueError(f'Unrecognized trace event header at line {line}: {text}')
            continue
        if events:
            events[-1]['end_line'] = line - 1
        number, action, function, file, row, column = match.groups()
        phase, _, trigger = action.partition(' ')
        events.append(dict(event=int(number), phase=phase, trigger=trigger,
                           function=function, file=file, source_line=int(row),
                           column=int(column), start_line=line, end_line=len(lines)))
    return events


def entry_identity_warnings(item):
    """Navigation warning only: an entry symbol used spatially only in the goal.

    Keep each premise/goal alternative separate. Inconsistent premises or other
    alternatives may discharge the VC, so this is never a proof-failure verdict.
    """
    if item.get('snapshot_role') == 'call-transition':
        return []
    warnings = []
    for pi, premise in enumerate(item.get('PRE') or []):
        if not isinstance(premise, dict):
            continue
        known = set(re.findall(r'\b[A-Za-z_]\w*_pre\b',
            json.dumps({k: premise.get(k) for k in ('PROP','SEP','LOCAL','GIVEN','RETURN')})))
        for qi, goal in enumerate(item.get('POST') or []):
            if not isinstance(goal, dict):
                continue
            required = set(re.findall(r'\b[A-Za-z_]\w*_pre\b', json.dumps(goal.get('SEP') or [])))
            bound = set(goal.get('EXISTS') or [])
            missing = sorted(required - known - bound)
            if missing:
                warnings.append(dict(pre_alternative=pi, post_alternative=qi,
                    entry_symbols=missing, status='inspect-origin-not-proof-verdict',
                    reason='Spatial goal mentions entry symbols absent from this premise; inspect lost entry identities, infeasible paths and existential scope.'))
    return warnings


def raw_store_address(cell):
    """Recognize only native store(address, value, type), without interpreting it."""
    if not isinstance(cell, str) or not cell.startswith('store(') or not cell.endswith(')'):
        return None
    parts, start, depth = [], 6, 0
    for i in range(6, len(cell) - 1):
        char = cell[i]
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
            if depth < 0:
                return None
        elif char == ',' and depth == 0:
            parts.append(cell[start:i].strip())
            start = i + 1
    parts.append(cell[start:-1].strip())
    return parts[0] if depth == 0 and len(parts) == 3 and all(parts) else None


def consumed_cell_warnings(item):
    """Find raw cells absent from a raw-only local-transformation target.

    This is syntactic navigation, not an alias/entailment solver. Opaque target
    predicates can own cells internally and are deliberately not diagnosed.
    """
    if item.get('kind') != 'which_implies_wit' or item.get('snapshot_role') == 'call-transition':
        return []
    warnings = []
    for pi, premise in enumerate(item.get('PRE') or []):
        if not isinstance(premise, dict):
            continue
        cells = [(cell, raw_store_address(cell)) for cell in premise.get('SEP') or []]
        for qi, goal in enumerate(item.get('POST') or []):
            if not isinstance(goal, dict) or goal.get('NL') or goal.get('OPTIMISTIC_HEAP'):
                continue
            if not isinstance(goal.get('SEP'), list):
                continue  # Missing spatial feedback is not an empty footprint.
            addresses = [raw_store_address(cell) for cell in goal['SEP'] if cell != 'emp']
            if any(address is None for address in addresses):
                continue
            absent = [cell for cell, address in cells if address is not None and address not in addresses]
            if absent:
                warnings.append(dict(pre_alternative=pi, post_alternative=qi,
                    premise_cells=absent, status='inspect-consumed-frame-not-proof-verdict',
                    reason='Raw cells in the written local premise have no identical address in this raw-only target. Check aliases, alternative feasibility and ownership preservation; consumed cells are not automatically framed.'))
    return warnings


def boundary_candidates(records):
    """Location-level navigation only, not logical equivalence or a repair verdict."""
    groups = {}
    for record in records:
        location = record["source_location"]
        # Unknown locations are deliberately not merged into one fake boundary.
        key = (location.get("file"), location.get("line"), location.get("column"))
        if key[0] is None or key[1] is None:
            key = ("unknown", record["id"])
        group = groups.setdefault(key, {
            "source_location": location, "records": [], "roles": [],
            "path_ids": [], "trace_events": [], "assessment": "unreviewed",
            "required_fact": None, "origin_and_binding": None, "planned_edit": None,
        })
        group["records"].append(record["id"])
        for field, values in (("roles", [record["role"]]),
                              ("path_ids", record["path_ids"]),
                              ("trace_events", record["trace_events"])):
            for value in values:
                if value not in group[field]:
                    group[field].append(value)
    return {
        "status": "navigation-candidates-not-semantic-review",
        "caution": "Same location is not equivalent obligation. Inspect paths, substitutions, clauses and frames.",
        "boundaries": [dict(id=f"boundary-{i:04d}", **group)
                       for i, group in enumerate(groups.values())],
    }


def index_batch(result, data, output):
    """Keep every worker's IDs local; never flatten cross-worker dependencies."""
    functions = data.get("functions")
    if not isinstance(functions, list):
        raise ValueError("Batch functions must be a list")
    output.mkdir(parents=True, exist_ok=False)
    workers = []
    counts = Counter()
    incomplete = []
    for number, function in enumerate(functions):
        if not isinstance(function, dict):
            raise ValueError("Batch function must be an object")
        namespace = f"worker-{number:04d}"
        worker_dir = output / namespace
        native = function.get("result")
        entry = {
            "namespace": namespace, "name": function.get("name"),
            "exit_code": function.get("exit_code"),
            "batch_pointer": f"/functions/{number}/result",
        }
        worker_dir.mkdir()
        (worker_dir / "receipt.json").write_text(json.dumps(function, ensure_ascii=False, indent=2) + "\n")
        if native is None:
            entry["error"] = "missing native feedback; inspect worker receipt"
            incomplete.append(namespace)
            workers.append(entry)
            continue
        _validate_native_feedback(native)
        # Save the embedded result too: the batch remains useful when original
        # worker directories have been archived. Trace coverage is then unknown.
        native_path = worker_dir / "native-result.json"
        native_path.write_text(json.dumps(native, ensure_ascii=False, indent=2) + "\n")
        trace = None
        directory = function.get("output_dir")
        if directory is not None:
            original = (result.parent / directory).resolve()
            if not original.is_relative_to(result.parent.resolve()):
                raise ValueError("Worker output_dir escapes batch directory")
            native_file = original / "result.json"
            if native_file.exists() and json.loads(native_file.read_text()) != native:
                raise ValueError(f"Worker {namespace}: native file differs from batch snapshot")
            if (original / "execution.txt").exists():
                trace = original / "execution.txt"
        indexed = index_feedback(native_path, trace, worker_dir / "index")
        entry.update(index=f"{namespace}/index/index.json",
                     boundary_candidates=f"{namespace}/index/boundary-candidates.json",
                     trace_present=trace is not None)
        counts.update(indexed["counts"])
        if function.get("exit_code") != 0 or native.get("errormessage") or function.get("error"):
            incomplete.append(namespace)
        workers.append(entry)
    index = {
        "schema": "qcp.function-batch-index.v1", "source": str(result),
        "feedback_sha256": digest(result), "counts": dict(counts), "functions": workers,
        "observations": {
            "executor_complete_reported": data.get("execution_complete"),
            "incomplete_workers": incomplete,
            "complete_coverage": "not-inferred", "semantic_support": "not-assessed",
        },
        "cautions": [
            "Read each worker's native index separately; bridge/path/manual IDs are local.",
            "Reported execution completion does not establish path coverage or valid VCs.",
        ],
    }
    (output / "index.json").write_text(json.dumps(index, ensure_ascii=False, indent=2) + "\n")
    (output / "boundary-candidates.json").write_text(json.dumps({
        "status": "worker-namespaced-navigation", "functions": workers,
    }, ensure_ascii=False, indent=2) + "\n")
    return index


def index_feedback(result, trace, output):
    data = json.loads(result.read_text())
    if data.get("schema") == "qcp.function-batch.v1":
        return index_batch(result, data, output)
    if data.get('schema') == 'qcp.program-point-sequence.v1':
        return index_sequence(result, data, output)
    if data.get('schema') == 'qcp.program-point-query.v1':
        return index_point(result, data, output, trace)
    _validate_native_feedback(data)
    output.mkdir(parents=True, exist_ok=False)
    (output / 'records').mkdir()
    events = trace_events(trace)
    by_location = defaultdict(list)
    for event in events:
        by_location[(event['file'], event['source_line'])].append(event)
    records = []
    counts = Counter()
    groups = defaultdict(list)
    native_links = defaultdict(list)
    bridge_ids = set()
    references = set()
    collections = [
        ('hybrid', '/hybrid_verification/HybridObligation',
         (data.get('hybrid_verification') or {}).get('HybridObligation') or []),
        ('native', '/manual_obligations', data.get('manual_obligations') or [])]
    collections.append(('derivation', '/FunctionDerivation', data.get('FunctionDerivation') or []))
    for kind, pointer, items in collections:
        for number, item in enumerate(items):
            record_id = f'{kind}-{number:04d}'
            record_file = output / 'records' / f'{record_id}.json'
            record_file.write_text(json.dumps(item, ensure_ascii=False, indent=2) + '\n')
            loc = item.get('source_location') or dict(file=item.get('fileName'),
                    line=item.get('line'), column=item.get('column'))
            derivation = kind == 'derivation'
            if derivation:
                loc = dict(file=item.get('fileName') or data.get('fileName'),
                           line=item.get('startLine'), end_line=item.get('endLine'), column=None)
            role = 'function-derivation' if derivation else item.get('purpose') or item.get('kind')
            counts[f'{kind}:{role}'] += 1
            group = json.dumps([loc.get('file'), loc.get('line'), role], ensure_ascii=False)
            groups[group].append(record_id)
            paths = sorted({s['path_id'] for side in ('PRE', 'POST')
                            for s in item.get(side) or [] if isinstance(s, dict) and s.get('path_id')})
            if item.get('bridge_id'):
                bridge_ids.add(item['bridge_id'])
            references.update(item.get('depends_on') or [])
            if item.get('manual_vc_id'):
                native_links[item['manual_vc_id']].append(record_id)
            records.append(dict(id=record_id, pointer=f'{pointer}/{number}',
                file=f'records/{record_id}.json', kind=kind, role=role,
                source_location=loc, path_ids=paths,
                target_scope='function-contract' if derivation else item.get('target_scope'),
                specification_derivation=(dict(function=item.get('functionName'),
                    target=item.get('currentName'), derived_by=item.get('derivedByName'),
                    auto_reported=item.get('auto'),
                    contract_fields_present={key: item.get(key) is not None for key in
                        ('currentSpecPre', 'currentSpecPost', 'derivedBySpecPre', 'derivedBySpecPost')})
                    if derivation else None),
                call_instance=(item.get('call_feedback') or {}).get('call_instance'),
                entry_identity_warnings=entry_identity_warnings(item) if kind=='native' else [],
                consumed_cell_warnings=consumed_cell_warnings(item) if kind=='native' else [],
                callee=(item.get('call_feedback') or {}).get('callee'),
                snapshot_role='specification-derivation' if derivation else item.get('snapshot_role', 'entailment'),
                bridge_id=item.get('bridge_id'), manual_vc_id=item.get('manual_vc_id'),
                depends_on=item.get('depends_on') or [],
                demand=item.get('demand'),
                pre_present=None if derivation else item.get('PRE') is not None,
                post_present=None if derivation else item.get('POST') is not None,
                trace_events=[e['event'] for e in by_location.get((loc.get('file'),loc.get('line')),[])]))
    index = dict(source=str(result), feedback_sha256=digest(result),
        trace=str(trace) if trace else None, trace_sha256=digest(trace) if trace else None,
        fatal_error=data.get('errormessage'), counts=dict(counts),
        observations=dict(functions_seen=sorted({e['function'] for e in events}),
            trace_events=len(events), complete_coverage='not-inferred',
            semantic_support='not-assessed'),
        records=records, entry_identity_review_records=[r['id'] for r in records
            if r['entry_identity_warnings']],
        consumed_cell_review_records=[r['id'] for r in records if r['consumed_cell_warnings']],
        specification_derivation_records=[r['id'] for r in records if r['kind']=='derivation'],
        callee_require_records=[r['id'] for r in records
            if r['role']=='check-NL' and r['target_scope']=='callee-require'],
        location_groups=[dict(key=json.loads(k),records=v) for k,v in groups.items()],
        manual_id_links=dict(native_links), dependency_ids_not_in_list=sorted(references-bridge_ids),
        trace_event_ranges=events,
        cautions=['Groups are navigation only, not equivalent or deduplicated goals.',
                  'Do not add native and hybrid counts as independent proof goals.',
                  'Call-transition POST is a produced conditional state, not an entailment target.',
                  'FunctionDerivation describes two named contracts, not one PRE/POST path pair; inspect its generated derivation VC.',
                  'Missing dependency IDs may reflect export scope, not absent obligations.',
                  'Definitions, headers and submitted source must also be inspected.'])
    (output / 'index.json').write_text(json.dumps(index, ensure_ascii=False, indent=2)+'\n')
    (output / 'boundary-candidates.json').write_text(
        json.dumps(boundary_candidates(records), ensure_ascii=False, indent=2) + '\n')
    return index


def _record_list(value, field, *, optional=False):
    if value is None and optional:
        return []
    if not isinstance(value, list) or any(not isinstance(item, dict) for item in value):
        raise ValueError(f'Invalid native feedback schema: {field} must be a list of objects or null')
    return value


def _validate_native_feedback(native):
    """Accept only the minimal schema-3 export or the legacy full native export."""
    if not isinstance(native, dict):
        raise ValueError('Invalid native feedback schema: expected an object')
    if 'schema_version' in native:
        if type(native['schema_version']) is not int or native['schema_version'] != 3:
            raise ValueError('Invalid native feedback schema: schema_version must be integer 3')
    else:
        full_types = {
            'program_point_query': (dict, type(None)), 'fileName': (str,),
            'functionName': (str,), 'loaded_strategies': (list,), 'result': (str,),
            'verificationStatus': (str,), 'symbolic_verified': (bool,),
            'has_manual_obligations': (bool,), 'manual_obligation_count': (int,),
            'covered_manual_obligation_count': (int,),
            'uncovered_manual_obligation_count': (int,),
            'unresolved_hybrid_obligation_count': (int,),
            'has_uncovered_manual_obligations': (bool,),
            'errormessage': (str, type(None)), 'warningmessage': (str, type(None)),
            'current_assertions': (list, type(None)),
            'hybrid_verification': (dict,),
            'FunctionDerivation': (list, type(None)), 'WitnessList': (list,),
        }
        missing = [field for field in (*full_types, 'manual_obligations') if field not in native]
        if missing:
            raise ValueError('Invalid native feedback schema: legacy full export missing ' + ', '.join(missing))
        for field, accepted in full_types.items():
            value = native[field]
            if not isinstance(value, accepted) or int in accepted and isinstance(value, bool):
                raise ValueError(f'Invalid native feedback schema: legacy field {field} has invalid type')
        for field in ('manual_obligation_count', 'covered_manual_obligation_count',
                      'uncovered_manual_obligation_count', 'unresolved_hybrid_obligation_count'):
            if native[field] < 0:
                raise ValueError(f'Invalid native feedback schema: legacy field {field} is negative')
        if any(not isinstance(item, str) for item in native['loaded_strategies']):
            raise ValueError('Invalid native feedback schema: loaded_strategies must contain strings')
        _record_list(native['WitnessList'], 'WitnessList')
        _record_list(native['current_assertions'], 'current_assertions', optional=True)
    manual = _record_list(native.get('manual_obligations'), 'manual_obligations', optional=True)
    if 'manual_obligations' not in native:
        raise ValueError('Invalid native feedback schema: manual_obligations is required')
    hybrid = native.get('hybrid_verification')
    if hybrid is not None and not isinstance(hybrid, dict):
        raise ValueError('Invalid native feedback schema: hybrid_verification must be an object or null')
    _record_list((hybrid or {}).get('HybridObligation'),
                 'hybrid_verification.HybridObligation', optional=True)
    _record_list(native.get('FunctionDerivation'), 'FunctionDerivation', optional=True)
    if 'schema_version' not in native:
        if native['manual_obligation_count'] != len(manual):
            raise ValueError('Invalid native feedback schema: manual obligation count differs from ledger')
        if native['has_manual_obligations'] is not bool(manual):
            raise ValueError('Invalid native feedback schema: has_manual_obligations differs from ledger')
        if native['has_uncovered_manual_obligations'] is not bool(native['uncovered_manual_obligation_count']):
            raise ValueError('Invalid native feedback schema: uncovered manual flag differs from count')
    return native


def _native_dependencies(native):
    _validate_native_feedback(native)
    return [*(native.get('manual_obligations') or []),
            *((native.get('hybrid_verification') or {}).get('HybridObligation') or [])]


def index_point(result, data, output, trace=None):
    native_path=result.parent/'native-result.json'
    if not native_path.is_file():
        raise ValueError('Program-point wrapper has no sibling native-result.json')
    native=json.loads(native_path.read_text())
    dependencies=_native_dependencies(native)
    if data.get('dependencies')!=dependencies:
        raise ValueError('Program-point wrapper and native VC ledger differ')
    if data.get('pending_mode')!=native.get('pending_mode'):
        raise ValueError('Program-point wrapper and native pending mode differ')
    if trace is None and (result.parent/'execution.txt').is_file():
        trace=result.parent/'execution.txt'
    indexed=index_feedback(native_path,trace,output)
    indexed['wrapper']={
        'schema':data['schema'],'source':str(result),
        'feedback_sha256':digest(result),'status':data.get('status'),
        'pending_mode':data.get('pending_mode'),'execution_scope':data.get('execution_scope'),
        'point_analysis_complete':data.get('point_analysis_complete'),
        'execution_complete':data.get('execution_complete'),
        'proof_status':data.get('proof_status')}
    indexed['observations']['wrapper_status']=data.get('status')
    indexed['observations']['point_analysis_complete_reported']=data.get('point_analysis_complete')
    indexed['cautions'].append('Program-point completion can retain open VCs and is not a proof verdict.')
    (output/'index.json').write_text(json.dumps(indexed,ensure_ascii=False,indent=2)+'\n')
    return indexed


def index_sequence(result, data, output):
    rows=data.get('rows')
    if not isinstance(rows,list) or data.get('queries')!=len(rows):
        raise ValueError('Invalid program-point sequence wrapper')
    output.mkdir(parents=True,exist_ok=False)
    queries=[];counts=Counter();incomplete=[]
    root=result.parent.resolve()
    for number,row in enumerate(rows):
        namespace=f'query-{number:04d}'
        entry={'namespace':namespace,'point':row.get('point') if isinstance(row,dict) else None,
               'returncode':row.get('returncode') if isinstance(row,dict) else None,
               'status':row.get('status') if isinstance(row,dict) else None}
        query_dir=output/namespace;query_dir.mkdir()
        (query_dir/'receipt.json').write_text(json.dumps(row,ensure_ascii=False,indent=2)+'\n')
        try:
            if not isinstance(row,dict) or not isinstance(row.get('output'),str):
                raise ValueError('missing point output')
            point_path=Path(row['output']).resolve()
            if not point_path.is_relative_to(root) or not point_path.is_file():
                raise ValueError('point output escapes or is unavailable')
            point_data=json.loads(point_path.read_text())
            if point_data.get('pending_mode')!=data.get('pending_mode'):
                raise ValueError('point pending mode differs from sequence')
            nested=index_feedback(point_path,None,query_dir/'index')
            entry.update(index=f'{namespace}/index/index.json',
                         boundary_candidates=f'{namespace}/index/boundary-candidates.json')
            counts.update(nested['counts'])
            if row.get('returncode')!=0 or not point_data.get('point_analysis_complete'):
                incomplete.append(namespace)
        except (OSError,ValueError,KeyError,TypeError) as exc:
            entry['error']=str(exc);incomplete.append(namespace)
        queries.append(entry)
    index={'schema':'qcp.program-point-sequence-index.v1','source':str(result),
        'feedback_sha256':digest(result),'counts':dict(counts),'queries':queries,
        'observations':{'all_complete_reported':data.get('all_complete'),
            'incomplete_queries':incomplete,'complete_coverage':'not-inferred',
            'semantic_support':'not-assessed'},
        'cautions':['Read each query index separately; IDs are query-local.',
                    'A live continuation preserves execution state, not a proof verdict.']}
    (output/'index.json').write_text(json.dumps(index,ensure_ascii=False,indent=2)+'\n')
    (output/'boundary-candidates.json').write_text(json.dumps({
        'status':'query-namespaced-navigation','queries':queries},ensure_ascii=False,indent=2)+'\n')
    return index


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('result',type=Path)
    parser.add_argument('--trace',type=Path)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    index=index_feedback(args.result,args.trace,args.out)
    print(json.dumps({'index':str(args.out/'index.json'),'counts':index['counts'],
                      'observations':index['observations']},ensure_ascii=False))


if __name__=='__main__':
    main()
