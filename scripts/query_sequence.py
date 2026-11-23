"""Run bounded, explicitly selected queries with one owned native checkpoint."""
from pathlib import Path
import json
import sys
import time

from native_continuation import NativeContinuation


def run_sequence(args, extra, parser):
    # Imported lazily to keep the ordinary one-point entry independent.
    import query_program_point as query
    if not sys.platform.startswith('linux'):
        parser.error('Native continuations currently require Linux')
    import os,signal
    if not hasattr(os,'pidfd_open') or not hasattr(signal,'pidfd_send_signal'):
        parser.error('Native continuations require Linux pidfd ownership tracking')
    if not args.cache_dir or args.execution_scope != 'point':
        parser.error('Continuation sequences require --cache-dir and point execution scope')
    try:
        points = json.loads(args.continuation_points.read_text())
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    if not isinstance(points, list) or len(points) > 1023:
        parser.error('Continuation points must be a JSON list of at most 1023 points')
    normalized = [dict(line=args.line, column=args.column, position=args.position)]
    for index,point in enumerate(points,2):
        if (not isinstance(point, dict) or not {'line'} <= point.keys() <= {'line','column','position','from_query'}
                or type(point['line']) is not int or point['line'] < 1
                or (point.get('column') is not None and
                    (type(point['column']) is not int or point['column'] < 1))
                or point.get('position', 'before') not in {'before','after'}
                or ('from_query' in point and (type(point['from_query']) is not int or
                    not 1<=point['from_query']<index or args.continuation_cache_size==1))):
            parser.error('Invalid continuation point')
        normalized.append(dict(line=point['line'], column=point.get('column'),
                               position=point.get('position','before'),
                               **({'from_query':point['from_query']} if 'from_query' in point else {})))
    output = args.output_dir.resolve()
    if any(output == candidate or output in candidate.parents
           for path in (args.file, args.continuation_points)
           for candidate in (path.absolute(),path.resolve())):
        parser.error('Continuation output tree must not contain source or point-list inputs')
    registry=query.implementations.ImplementationDependencies(args.implementation_dependencies)
    try:registry.guard_destinations(registry.snapshot(),output,args.cache_dir.resolve())
    except (OSError,ValueError) as exc:parser.error(str(exc))
    output.mkdir(parents=True, exist_ok=True)
    query.save(output/'continuation-request.json',dict(
        schema='qcp.program-point-sequence.v1',source=str(args.file.resolve()),
        pending_mode=args.pending_mode,points=normalized))
    rows = []
    start = time.monotonic()
    if args.continuation_cache_size>1:
        from native_checkpoint_cache import NativeCheckpointCache
        session=NativeCheckpointCache(args.continuation_cache_size)
    else:session=NativeContinuation()
    with session:
        for index, point in enumerate(normalized,1):
            if args.continuation_cache_size>1 and 'from_query' in point:
                prior=rows[point['from_query']-1].get('continuation') or {}
                session.select_entry(prior.get('checkpoint') or 'unavailable-query-'+str(point['from_query']))
            dest = output / f'query-{index:04d}'
            command = [str(args.file),'--function',args.function,'--line',str(point['line']),
                '--position',point['position'],'--update-mode',args.update_mode,
                '--update-policy',args.update_policy,'--pending-mode',args.pending_mode,
                '--execution-scope',args.execution_scope,
                '--deadline',str(args.deadline),'--cache-dir',str(args.cache_dir),'-o',str(dest)]
            if point['column'] is not None:command += ['--column',str(point['column'])]
            for name in ('updater_config','symexec_bin','cache_updater_dependencies','implementation_dependencies','updater_cache_dir'):
                value=getattr(args,name)
                if value is not None:command += ['--'+name.replace('_','-'),str(value)]
            for dependency in args.cache_dependency:command += ['--cache-dependency',str(dependency)]
            if args.refresh_cache:command += ['--refresh-cache']
            if args.record_structure:command += ['--record-structure']
            if args.resume_literal_edits:command += ['--resume-literal-edits']
            if args.resume_statement_edits:command += ['--resume-statement-edits']
            if args.resume_condition_edits:command += ['--resume-condition-edits']
            command += ['--',*extra]
            status = query.main(command,native_session=session)
            result = json.loads((dest/'result.json').read_text())
            rows.append(dict(point=point,returncode=status,status=result['status'],
                output=str(dest/'result.json'),continuation=result.get('continuation'),
                cache=result.get('cache'),wall_seconds=result['wall_seconds']))
            query.save(output/'continuation-progress.json',dict(completed=len(rows),total=len(normalized),rows=rows))
    for row in rows:
        if row['continuation']:
            row['continuation'].update(live=False,closed_after_sequence=True)
            path=Path(row['output']);point_result=json.loads(path.read_text())
            point_result['continuation']=row['continuation'];query.save(path,point_result)
    query.save(output/'continuation-progress.json',dict(completed=len(rows),total=len(normalized),rows=rows))
    result=dict(schema='qcp.program-point-sequence.v1',queries=len(rows),rows=rows,
        pending_mode=args.pending_mode,
        wall_seconds=time.monotonic()-start,all_complete=all(r['returncode']==0 for r in rows),
        live_continuations=0,proof_status='not_claimed')
    if args.continuation_cache_size>1:
        result['checkpoint_cache']=dict(session.stats,max_checkpoints=args.continuation_cache_size,
                                       remaining_checkpoints=len(session.nodes),live=False)
    query.save(output/'continuation-result.json',result)
    return 124 if any(r['returncode']==124 for r in rows) else 0 if result['all_complete'] else 2
