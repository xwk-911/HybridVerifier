#!/usr/bin/env python3
"""Query native operation snapshots; a captured state is not a proof verdict."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import shutil
import shlex
import tempfile
import subprocess
import sys
import time
import uuid

from run_symexec import ROOT, project_options, run_environment
from hybrid_updater_config import manifest, native_command, resolve_config
from program_structure import graph_for
import input_snapshot
import point_cache
import implementation_dependencies as implementations
import source_body_dependencies as source_implementations
import proof_dependencies


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    fd,name=tempfile.mkstemp(prefix='.'+path.name+'-',dir=path.parent)
    temp=Path(name)
    try:
        with os.fdopen(fd,'w') as stream:
            stream.write(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
        temp.replace(path)
    finally:temp.unlink(missing_ok=True)


def journal(path):
    if not path.exists(): return []
    rows=[]
    for line in path.read_bytes().splitlines(keepends=True):
        if not line.endswith(b'\n'): break  # Killed while writing a record.
        rows.append(json.loads(line))
    return rows


def dependencies(raw):
    hybrid=raw.get('hybrid_verification') or {}
    return [*(raw.get('manual_obligations') or []),*(hybrid.get('HybridObligation') or [])]


def invoke(command, cwd, env, stdout_path, stderr_path, timeout, *, measurement=None):
    if sys.platform=='linux':
        from native_branch import NativeFunctionExecution
        owner=NativeFunctionExecution(1,1)
        try:
            return owner.invoke(command,cwd,env,stdout_path.parent,timeout,
                stdout_path=stdout_path,stderr_path=stderr_path)
        finally:
            if owner.receipt is not None:
                if measurement is not None:measurement.update(owner.receipt.get('timing',{}))
                save(stdout_path.with_name(stdout_path.stem+'.ownership.json'),owner.receipt)
    with stdout_path.open('wb') as stdout, stderr_path.open('wb') as stderr:
        child = subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                                 stdin=subprocess.DEVNULL, start_new_session=True)
        try:
            child.wait(timeout=timeout)
            return child.returncode, False
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as exc:
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                child.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                child.wait()
            if isinstance(exc, KeyboardInterrupt):
                raise
            return child.returncode, True


def main(argv=None, *, native_session=None):
    query_started=time.monotonic()
    phase_timing=dict(schema='qcp.query-execution-timing.v1',
        structure=dict(executed=False,dispatch_wall_seconds=0,owned={}),
        execution=dict(native_executed=False,dispatch_wall_seconds=0,kind='not_started',owned={}),
        scope='Current invocation only. Dispatch wall includes updater waiting; root CPU excludes child processes and includes native parse/execute/export. No elapsed-minus-updater estimate.')
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('file',type=Path)
    parser.add_argument('--function',required=True)
    parser.add_argument('--line',type=int,required=True)
    parser.add_argument('--column',type=int)
    parser.add_argument('--position',choices=['before','after'],default='before')
    parser.add_argument('--update-mode',choices=['step','gradual'],default='step')
    parser.add_argument('--update-policy',choices=['step','point','fragment','boundary'],default='boundary',
                        help='NL update scheduling policy (default: boundary)')
    parser.add_argument('--pending-mode',choices=['off','on'],default='off',
                        help='resource PendingFrame quarantine/restoration policy (default: off)')
    parser.add_argument('--execution-scope',choices=['point','whole-function'],default='point',
                        help='point stops after all relevant arrivals; whole-function retains the original baseline')
    parser.add_argument('--record-structure', action='store_true',
                        help='also record complete structure and freeze native inputs in whole-function mode')
    parser.add_argument('--updater-config',type=Path,help='command configuration JSON (default: updater.json)')
    parser.add_argument('--deadline',type=float,default=120)
    parser.add_argument('--branch-jobs',type=int,default=1,help='native branch workers per selected function')
    parser.add_argument('--task-jobs',type=int,help='global native task limit (defaults to --branch-jobs)')
    parser.add_argument('--updater-jobs',type=int,default=1,help='independent global updater concurrency limit')
    parser.add_argument('--path-updater-jobs',type=int,default=1,
        help='overlap independent path updater requests within one native operation (default: serial)')
    parser.add_argument('--cache-dir',type=Path,help='reuse complete point results after checking all recorded dependencies')
    parser.add_argument('--updater-cache-dir',type=Path,
        help='memoize exact updater transitions under an explicit static-context-transition dependency policy; C still executes')
    parser.add_argument('--reuse-unexecuted-literals',action='store_true',
        help='reuse read-only observations after isolated integer edits outside every target-reaching CFG prefix')
    parser.add_argument('--reuse-callee-bodies',action='store_true',
        help='reuse read-only caller observations after checked constant-return callee edits; requires cache and projected updater context in mixed mode')
    parser.add_argument('--reuse-callee-implementations',action='store_true',
        help='reuse conditional read-only caller observations after body/CFG edits under unchanged callee interfaces; requires explicit contract-context adapter policy in mixed mode')
    parser.add_argument('--continuation-points',type=Path,
        help='JSON list of later points to query using an owned native continuation; requires --cache-dir')
    parser.add_argument('--continuation-cache-size',type=int,default=1,
        help='1 advances one checkpoint; 2..32 retain immutable entry/exit checkpoints and fragment observations')
    parser.add_argument('--resume-condition-edits',action='store_true',
        help='fork a retained checkpoint and reparse a future isolated if-header; requires a checkpoint pool')
    parser.add_argument('--resume-statement-edits',action='store_true',
        help='allow checked future simple statement replacement in one live native continuation')
    parser.add_argument('--resume-literal-edits',action='store_true',
        help='allow checked future int assignments in one live native continuation')
    parser.add_argument('--refresh-cache',action='store_true',help='execute afresh and replace a cache entry')
    parser.add_argument('--cache-updater-dependencies',type=Path,help='complete semantic dependency declaration for an external updater')
    parser.add_argument('--cache-dependency',type=Path,action='append',default=[],help='additional proof/context file to bind, including a currently absent file')
    parser.add_argument('--implementation-dependencies',type=Path,
        help='proof-only implementation registry; refresh body versions/debt independently of abstract caller execution')
    parser.add_argument('--symexec-bin',type=Path)
    parser.add_argument('-o','--output-dir',type=Path,required=True)
    words=list(sys.argv[1:] if argv is None else argv)
    split=words.index('--') if '--' in words else len(words)
    args=parser.parse_args(words[:split]);extra=words[split+1:]
    if args.reuse_callee_implementations:args.reuse_callee_bodies=True
    if args.task_jobs is None:args.task_jobs=args.branch_jobs
    if any(not 1<=n<=64 for n in [args.branch_jobs,args.task_jobs,args.updater_jobs,args.path_updater_jobs]):
        parser.error('branch, task and updater limits must be in 1..64')
    if args.branch_jobs>1 and (args.execution_scope!='point' or args.continuation_points or native_session):
        parser.error('Native branch workers currently require point scope without live continuation sequences')
    if args.path_updater_jobs>1 and (sys.platform!='linux' or args.continuation_points or native_session):
        parser.error('Parallel path updater requests require Linux without live continuation sequences')
    if args.updater_cache_dir and (not args.cache_dir or not args.cache_updater_dependencies or args.update_mode=='gradual'):
        parser.error('Updater transition caching requires mixed mode, --cache-dir and --cache-updater-dependencies')
    if args.reuse_unexecuted_literals and (args.reuse_callee_bodies or not args.cache_dir or args.execution_scope!='point'
            or args.continuation_points or native_session is not None
            or (args.update_mode!='gradual' and not args.updater_cache_dir)):
        parser.error('Unexecuted literal reuse requires separate cached point observations; mixed mode requires an updater memo')
    if args.reuse_callee_bodies and (not args.cache_dir or args.execution_scope!='point'
            or args.continuation_points or native_session is not None
            or (args.update_mode!='gradual' and not args.updater_cache_dir)):
        parser.error('Callee body reuse requires cached point queries without live continuations; mixed mode also requires --updater-cache-dir')
    if args.line<1 or not math.isfinite(args.deadline) or args.deadline<=0 or (args.column is not None and args.column<1):
        parser.error('line, column and deadline must be positive')
    if args.update_mode=='gradual' and args.updater_config:
        parser.error('The gradual mode does not use an updater adapter')
    if not args.cache_dir and (args.refresh_cache or args.cache_updater_dependencies or args.cache_dependency):
        parser.error('Cache options require --cache-dir')
    if args.implementation_dependencies and args.execution_scope!='point':
        parser.error('Implementation proof dependencies currently require point execution scope')
    if not 1<=args.continuation_cache_size<=32:
        parser.error('Continuation cache size must be between 1 and 32')
    if args.continuation_cache_size!=1 and args.continuation_points is None:
        parser.error('Continuation checkpoint caching requires --continuation-points')
    if (args.resume_literal_edits or args.resume_statement_edits) and (not args.cache_dir or args.execution_scope!='point'
            or (args.resume_literal_edits and not args.resume_statement_edits and args.continuation_cache_size!=1)
            or (native_session is None and args.continuation_points is None)
            or (args.update_mode!='gradual' and not args.updater_cache_dir)):
        parser.error('Edited continuation requires one cached live checkpoint; mixed mode requires projected updater caching')
    if (args.resume_literal_edits or args.resume_statement_edits) and native_session is not None:
        from native_continuation import NativeContinuation
        from native_checkpoint_cache import NativeCheckpointCache
        if not isinstance(native_session,NativeContinuation) and not (args.resume_statement_edits and isinstance(native_session,NativeCheckpointCache)):
            parser.error('Edited continuation requires NativeContinuation or an enabled statement-edit checkpoint pool')
    if args.resume_condition_edits:
        from native_checkpoint_cache import NativeCheckpointCache
        if (args.resume_statement_edits or args.resume_literal_edits or not args.cache_dir or
                args.execution_scope!='point' or (args.update_mode!='gradual' and not args.updater_cache_dir) or
                (native_session is None and (args.continuation_points is None or args.continuation_cache_size<2)) or
                (native_session is not None and not isinstance(native_session,NativeCheckpointCache))):
            parser.error('Condition edits require an owned checkpoint pool, separately from literal/statement edits; mixed mode requires projected updater caching')
    if args.continuation_points is not None:
        if native_session is not None:parser.error('Nested continuation sequences are unsupported')
        from query_sequence import run_sequence
        return run_sequence(args,extra,parser)
    if native_session is not None:
        if not args.cache_dir or args.execution_scope!='point':
            parser.error('Native continuation requires guarded point execution')
        native_session.receipt=None
    source=args.file.resolve()
    if not source.is_file(): parser.error('Input file does not exist')
    for arg in extra:
        if arg.split('=',1)[0] in {'--input-file','--input-file-path','--function','--list-functions','--program-structure',
            '--query-line','--query-column','--query-position','--defer-function-execution',
            '--pending-mode',
            '--state-events-file','--Json-output','--execution-log','--goal-file','--coq-output-dir',
            '--proof-auto-file','--proof-manual-file','--json-debug-file','--program-path'}:
            parser.error('Input, selection and output options are managed by the query')
    binary=(args.symexec_bin or Path(os.environ.get('QCP_SYMEXEC_BIN',ROOT/'build/debug/symexec'))).resolve()
    if not binary.is_file(): parser.error('Build symexec or specify --symexec-bin')
    output=args.output_dir.resolve()
    proof_registry=implementations.ImplementationDependencies(args.implementation_dependencies)
    try:
        initial_proof=proof_registry.snapshot()
        proof_registry.guard_destinations(initial_proof,output,args.cache_dir.resolve() if args.cache_dir else None)
    except (OSError,ValueError) as exc:parser.error(str(exc))
    if args.cache_dir:
        cache_root=args.cache_dir.resolve()
        if cache_root==output or cache_root in output.parents or output in cache_root.parents:
            parser.error('Cache and output directories must be separate trees')
    if args.updater_cache_dir:
        memo_root=args.updater_cache_dir.resolve()
        for tree in (output,cache_root):
            if memo_root==tree or memo_root in tree.parents or tree in memo_root.parents:
                parser.error('Updater cache, point cache and output must be separate trees')
        for path in (source,args.updater_config,args.cache_updater_dependencies,*args.cache_dependency):
            if path and any(memo_root==p or memo_root in p.parents for p in (Path(path).absolute(),Path(path).resolve())):
                parser.error('Updater cache must not contain source, configuration or dependency inputs')
    output.mkdir(parents=True,exist_ok=True)
    artifacts={'request.json','native-result.json','stderr.log','execution.txt','states.jsonl','result.json',
               'updater-config.resolved.json','structure.json','structure-stderr.log','control-slice.json',
               'input-snapshot.json','cache-context.json','updater','cache-origin','inputs-cache'}
    if any((output/name).resolve()==source for name in artifacts):
        parser.error('Output artifacts must not overwrite the input source')
    # A rejected invocation may exit before the native journal is opened.
    # Never interpret records left over from an earlier use of this directory.
    for name in ('states.jsonl','execution.txt','stderr.log','result.json','native-result.json',
                 'structure.json','structure-stderr.log','control-slice.json','input-snapshot.json','cache-context.json'):
        (output/name).unlink(missing_ok=True)
    for name in ('updater','cache-origin','inputs-cache','literal-edit-origin','statement-edit-origin','checkpoint-edit-attempts','condition-edit-origin','callee-reuse-origin','unexecuted-literal-origin'):
        if (output/name).exists():
            history=output/'history'/uuid.uuid4().hex;history.mkdir(parents=True)
            (output/name).rename(history/name)
    original_hash=digest(source)
    binary_hash=digest(binary)
    cwd,flags=project_options(source)
    command=[str(binary),'--Json-output','--full-json','--no-coq-gen','--no-strategy-gen','--no-exec-info',
             *flags,'--input-file='+str(source),'--function='+args.function,
             '--pending-mode='+args.pending_mode,
             '--state-events-file='+str(output/'states.jsonl'),
             '--execution-log='+str(output/'execution.txt'),*extra]
    demand=args.execution_scope=='point'
    needs_structure=args.record_structure or demand or bool(args.cache_dir)
    if demand:
        command += ['--query-line='+str(args.line),'--query-position='+args.position]
        if args.column is not None: command += ['--query-column='+str(args.column)]
    structure_command = [str(binary), '--program-structure', '--no-coq-gen', '--no-strategy-gen',
                         '--no-exec-info', *flags, '--input-file='+str(source),
                         '--pending-mode='+args.pending_mode, *extra]
    env=run_environment()
    env['QCP_UPDATER_PATH_JOBS']=str(args.path_updater_jobs)
    for key in list(env):
        if key.startswith(('QCP_BRANCH_','QCP_EXECUTION_')) or key=='QCP_UPDATER_TASK_ID':
            env.pop(key,None)
    for key in ('QCP_UPDATER_MEMO_ROOT','QCP_UPDATER_MEMO_CONTEXT','QCP_UPDATER_MEMO_CONTEXT_SHA256'):
        env.pop(key,None)
    if args.updater_cache_dir:env['QCP_UPDATER_MEMO_ROOT']=str(memo_root)
    env.pop('QCP_NATIVE_CONTINUATION_FD',None)
    env.pop('QCP_NATIVE_CONTINUATION_TOKEN',None)
    env.pop('QCP_NATIVE_LITERAL_EDITS',None)
    if args.resume_literal_edits:env['QCP_NATIVE_LITERAL_EDITS']='1'
    env.pop('QCP_NATIVE_STATEMENT_EDITS',None)
    if args.resume_statement_edits:env['QCP_NATIVE_STATEMENT_EDITS']='1'
    env.pop('QCP_NATIVE_CONDITION_EDITS',None)
    if args.resume_condition_edits:env['QCP_NATIVE_CONDITION_EDITS']='1'
    # Each invocation owns a new directory. A repeated output path cannot
    # replay an earlier snapshot or mutate another query's captured inputs.
    snapshot_dir=Path(tempfile.mkdtemp(prefix='inputs-',dir=output)) if needs_structure else None
    env.pop('QCP_INPUT_SNAPSHOT_DIR',None);env.pop('QCP_INPUT_SNAPSHOT_MODE',None)
    env.pop('QCP_UPDATER_INPUT_SNAPSHOT_SHA256',None)
    if snapshot_dir:
        env.update(QCP_INPUT_SNAPSHOT_DIR=str(snapshot_dir),QCP_INPUT_SNAPSHOT_MODE='record')
    env.update(QCP_HYBRID_NL_CHECK='off',QCP_HYBRID_NL_SOURCE_FILE=str(source),
               QCP_HYBRID_PENDING_MODE=args.pending_mode,
               QCP_QUERY_FILE=str(source),QCP_QUERY_LINE=str(args.line),
               QCP_QUERY_COLUMN=str(args.column or ''),QCP_QUERY_POSITION=args.position,
               QCP_UPDATER_RECORDS=str(output/'updater'),
               QCP_UPDATER_ANALYSIS_ID=uuid.uuid4().hex,
               QCP_UPDATER_SOURCE_SHA256=original_hash,
               QCP_UPDATER_ENGINE_SHA256=binary_hash,
               QCP_HYBRID_UPDATE_POLICY=args.update_policy)
    owned_updater_pool=False
    if args.update_mode=='gradual':
        env['QCP_HYBRID_NL_UPDATE']='gradual';provider=None;config=None
    else:
        try:
            config=resolve_config(args.updater_config)
        except (ValueError,OSError) as exc:
            parser.error(str(exc))
        config_path=output/'updater-config.resolved.json'
        save(config_path,config)
        env['QCP_HYBRID_NL_UPDATE']='external'
        env['QCP_HYBRID_NL_UPDATE_CMD']=native_command(ROOT)
        env['QCP_UPDATER_CONFIG']=str(config_path)
        provider=manifest(config)
        env['QCP_UPDATER_CONFIG_SHA256']=provider['config_sha256']
        if args.path_updater_jobs>1:
            slots=env.get('QCP_UPDATER_LIMIT_DIR')
            if not slots:
                slots=tempfile.mkdtemp(prefix='path-updater-slots-',dir=output)
                owned_updater_pool=True
            elif not Path(slots).is_dir():
                parser.error('Inherited updater pool directory is unavailable')
            try:limit=int(env.get('QCP_UPDATER_LIMIT_JOBS',str(args.updater_jobs)))
            except ValueError:parser.error('Inherited updater limit must be an integer')
            if not 1<=limit<=64:parser.error('Inherited updater limit must be in 1..64')
            env.update(QCP_UPDATER_LIMIT_DIR=str(slots),QCP_UPDATER_LIMIT_JOBS=str(min(limit,args.updater_jobs)),
                QCP_UPDATER_ORIGINAL_CMD=env['QCP_HYBRID_NL_UPDATE_CMD'],
                QCP_HYBRID_NL_UPDATE_CMD=shlex.join([sys.executable,str(ROOT/'scripts/hybrid_updater_limit.py')]))
    save(output/'request.json',dict(source=str(source),source_sha256=original_hash,
        binary_sha256=binary_hash,function=args.function,line=args.line,column=args.column,
        position=args.position,update_mode=args.update_mode,update_policy=args.update_policy,
        pending_mode=args.pending_mode,updater=provider,
        deadline_seconds=args.deadline,argv=command,cwd=str(cwd),
        execution_scope=args.execution_scope,structure_argv=structure_command if needs_structure else None))
    started=query_started;timed_out=False
    def refresh_proof(result,active_cache):
        try:
            updated=implementations.refresh(result,proof_registry,initial_proof,active_cache,output)
            updated=source_implementations.refresh(updated,output,source,cwd,active_cache,
                registry=proof_registry,initial=initial_proof,binary=binary,env=env,extra=extra,
                deadline=started+args.deadline)
            if (args.implementation_dependencies or 'implementation_dependencies' in updated or
                    'source_implementation_dependencies' in updated) and time.monotonic()>=started+args.deadline:
                raise TimeoutError('Implementation proof refresh exceeded the query deadline')
            return updated
        except TimeoutError as exc:
            partial=implementations.unavailable(result,proof_registry,exc) if args.implementation_dependencies else result
            partial=source_implementations.unavailable(partial,exc)
            partial.update(status='partial',timed_out=True,point_analysis_complete=False,
                execution_complete=False,dependencies_complete=False,path_coverage='partial_analysis')
            return partial
        except (OSError,ValueError) as exc:
            updated=implementations.unavailable(result,proof_registry,exc) if args.implementation_dependencies else result
            return source_implementations.unavailable(updated,exc)
    cache=None;cache_receipt=None
    if args.cache_dir:
        def make_cache_binding():
            binding_env={k:v for k,v in env.items() if not (owned_updater_pool and k=='QCP_UPDATER_LIMIT_DIR')}
            return point_cache.binding(source=source,binary=binary,cwd=cwd,flags=flags,extra=extra,
                selection={k:getattr(args,k) for k in ['function','line','column','position',
                    'update_mode','update_policy','pending_mode','execution_scope','deadline','branch_jobs','task_jobs','updater_jobs',
                    'reuse_callee_bodies','reuse_callee_implementations','reuse_unexecuted_literals','path_updater_jobs','resume_literal_edits','resume_statement_edits','resume_condition_edits']},
                provider=provider,config=config,env=binding_env,adapter_declaration=args.cache_updater_dependencies,
                proof_dependencies=args.cache_dependency,config_path=args.updater_config,
                resolved_config_path=output/'updater-config.resolved.json' if config is not None else None)
        try:
            cache=point_cache.PointCache(args.cache_dir,make_cache_binding,output,deadline=started+args.deadline)
            save(output/'cache-context.json',dict(schema=point_cache.SCHEMA,key=cache.key,binding=cache.binding))
            if args.refresh_cache:
                cached=None;cache_receipt=dict(schema=point_cache.SCHEMA,key=cache.key,status='miss',reason='explicit_refresh')
            else:cached,cache_receipt=cache.load()
        except TimeoutError as exc:
            if cache is None:parser.error(str(exc))
            cached=None;cache_receipt=dict(schema=point_cache.SCHEMA,key=cache.key,status='miss',reason='cache_wait_deadline')
        except (ValueError,OSError) as exc:parser.error(str(exc))
        if cached is not None and time.monotonic()-started<args.deadline:
            cached.update(cache=cache_receipt,wall_seconds=time.monotonic()-started)
            # Old timings are provenance, never the current hot query's work.
            phase_timing['origin']=cached.get('execution_timing')
            phase_timing['execution']['kind']='point_result_cache_hit'
            cached['execution_timing']=phase_timing
            if 'updater_memo' in cached:
                cached['updater_memo']=dict(schema='qcp.updater-transition-memo.v1',requests=0,hits=0,
                    adapter_calls=0,origin=cached['updater_memo'],point_result_hit=True)
            if 'branch_execution' in cached:
                cached['branch_execution']=dict(status='not_used_cache_hit',live_tasks=0,origin=cached['branch_execution'])
            if 'continuation' in cached:
                cached['continuation']={'status':'not_used_cache_hit','live':False,
                                        'origin':cached['continuation']}
            cached=refresh_proof(cached,cache)
            if not cached['timed_out'] and (args.implementation_dependencies or 'implementation_dependencies' in cached or
                    'source_implementation_dependencies' in cached):
                changes=cache.current_changes()
                if changes:
                    cached.update(status='input_changed',states=[],point_analysis_complete=False,
                        execution_complete=False,dependencies_complete=False,include_versions_verified=False,
                        changed_inputs=changes,path_coverage='partial_analysis')
                    cache_receipt['status']='invalidated_after_proof_refresh'
                    if native_session:native_session.close()
                cached['wall_seconds']=time.monotonic()-started
            save(output/'result.json',cached)
            request=json.loads((output/'request.json').read_text())
            save(output/'request.json',{**request,'input_snapshot_sha256':cached['input_snapshot_sha256'],
                'structure_sha256':cached.get('structure_sha256'),
                'cache':cache_receipt})
            if snapshot_dir:snapshot_dir.rmdir()
            print(json.dumps(dict(status=cached['status'],states=len(cached['states']),
                dependencies=len(cached['dependencies']),cache='hit',output=str(output/'result.json'))))
            if cached['timed_out'] and native_session:native_session.close()
            return 124 if cached['timed_out'] else 0 if cached['status'] in {'conditional','available'} else 2
        # A failed restore must never leave old journals visible to a failed cold analysis.
        for name in (*point_cache.ARTIFACTS,'input-snapshot.json'):
            if name!='cache-context.json':(output/name).unlink(missing_ok=True)
        for name in ('cache-origin','inputs-cache'):
            if (output/name).exists():
                history=output/'history'/uuid.uuid4().hex;history.mkdir(parents=True)
                (output/name).rename(history/name)
    structure_complete=False; structure_error=None; slice_data=None; structure_hash=None
    structure_code=None; engine_code=None; input_inventory=None; input_changes=[]
    if needs_structure:
        remaining=args.deadline-(time.monotonic()-started)
        if remaining<=0:timed_out=True
        else:
            phase_started=time.monotonic();phase_timing['structure']['executed']=True
            structure_code,timed_out=invoke(structure_command,cwd,env,output/'structure.json',
                                           output/'structure-stderr.log',remaining,
                                           measurement=phase_timing['structure']['owned'])
            phase_timing['structure']['dispatch_wall_seconds']=time.monotonic()-phase_started
        try:
            if structure_code or timed_out:
                raise ValueError('Complete program structure was not obtained')
            structure_bytes=(output/'structure.json').read_bytes()
            structure=json.loads(structure_bytes)
            structure_hash=hashlib.sha256(structure_bytes).hexdigest()
            input_inventory=input_snapshot.inventory(snapshot_dir)
            input_changes=input_snapshot.changes(snapshot_dir,input_inventory)
            if digest(source)!=original_hash:input_changes.append(str(source))
            if digest(binary)!=binary_hash:input_changes.append(str(binary))
            if input_changes:
                raise ValueError('Inputs changed during complete preflight')
            save(output/'input-snapshot.json',{**input_inventory,'directory':snapshot_dir.name})
            env.update(QCP_INPUT_SNAPSHOT_MODE='replay',
                       QCP_UPDATER_INPUT_SNAPSHOT_SHA256=input_inventory['sha256'])
            request=json.loads((output/'request.json').read_text())
            save(output/'request.json',{**request,'input_snapshot_sha256':input_inventory['sha256'],
                                       'structure_sha256':structure_hash})
            graph=graph_for(structure,args.function)
            slice_data=graph.slice(source,args.line,args.position,args.column,cwd,
                                   {f['name'] for f in structure['functions']})
            slice_data['input_binding']={'source_sha256':original_hash,'engine_sha256':binary_hash,
                                         'structure_sha256':structure_hash,
                                         'include_versions_verified':True,
                                         'input_snapshot_sha256':input_inventory['sha256']}
            save(output/'control-slice.json',slice_data)
            if args.updater_cache_dir:
                import updater_memo
                context_path,context_hash=updater_memo.prepare(memo_root,snapshot_dir,input_inventory,
                    structure,source,cache.binding)
                env.update(QCP_UPDATER_MEMO_CONTEXT=str(context_path),
                           QCP_UPDATER_MEMO_CONTEXT_SHA256=context_hash)
            structure_complete=True
        except (ValueError,KeyError,TypeError,OSError) as exc:
            structure_error=str(exc)
    callee_reuse=None
    if (args.reuse_callee_bodies or args.reuse_unexecuted_literals) and structure_complete and not args.refresh_cache:
        import callee_body_reuse
        try:
            callee_reuse=callee_body_reuse.load(cache,structure,snapshot_dir,input_inventory,source,args.function,implementations=args.reuse_callee_implementations,unexecuted_literals=args.reuse_unexecuted_literals)
        except TimeoutError:
            timed_out=True
        except (OSError,ValueError,KeyError,TypeError,StopIteration) as exc:
            callee_reuse=dict(schema='qcp.unexecuted-literal-result-reuse.v1' if args.reuse_unexecuted_literals else callee_body_reuse.SCHEMA,status='miss',reason=str(exc))
        if not callee_reuse or callee_reuse.get('status')!='hit':
            for name in ('native-result.json','states.jsonl','execution.txt','stderr.log'):
                (output/name).unlink(missing_ok=True)
    reused_caller=bool(callee_reuse and callee_reuse.get('status')=='hit')
    if reused_caller:
        engine_code=0
    elif not timed_out and (not needs_structure or structure_complete):
        remaining=args.deadline-(time.monotonic()-started)
        if remaining<=0:
            timed_out=True
        else:
            phase_started=time.monotonic()
            if args.branch_jobs>1:
                phase_timing['execution']['kind']='branch_control'
                from native_branch import NativeBranchExecution
                branch_executor=NativeBranchExecution(args.branch_jobs,args.task_jobs,args.updater_jobs)
                engine_code,timed_out=branch_executor.invoke(command,cwd,env,output,remaining)
            elif native_session is None:
                phase_timing['execution']['kind']='owned_serial' if sys.platform=='linux' else 'process_group'
                engine_code,timed_out=invoke(command,cwd,env,output/'native-result.json',
                                            output/'stderr.log',remaining,
                                            measurement=phase_timing['execution']['owned'])
            else:
                phase_timing['execution']['kind']='native_continuation_dispatch'
                engine_code,timed_out=native_session.invoke(command,cwd,env,output,remaining,
                    cache.binding,input_inventory['sha256'],
                    {'line':args.line,'column':args.column,'position':args.position})
            phase_timing['execution']['dispatch_wall_seconds']=time.monotonic()-phase_started
    rows=journal(output/'states.jsonl')
    phases={'before':{'BEFORE statement','BEFORE expression'},'after':{'AFTER statement','AFTER expression'}}
    selected=[e for e in rows if e['function']==args.function and e['line']==args.line
              and e['phase'] in phases[args.position]
              and e['file'] and Path(e['file']).resolve()==source
              and (args.column is None or e['column']==args.column)]
    if input_inventory:
        input_changes=input_snapshot.changes(snapshot_dir,input_inventory)
    for path,expected in ((source,original_hash),(binary,binary_hash)):
        try:matches=digest(path)==expected
        except OSError:matches=False
        if not matches and str(path) not in input_changes:input_changes.append(str(path))
    changed=bool(input_changes)
    if cache:
        try:
            current_context=cache.make_binding()
            context_changed=current_context!=cache.binding
            context_changes=point_cache.changed_context_keys(cache.binding,current_context)
        except (OSError,ValueError):context_changes=['context_unreadable'];context_changed=True
        if context_changed:
            input_changes.append('cache_analysis_context');changed=True
            cache_receipt['changed_context_keys']=context_changes
    if changed:selected=[]
    for e in selected:
        observation_source=callee_reuse['origin_source_sha256'] if reused_caller else original_hash
        identity=[observation_source,args.pending_mode,e['function'],e['line'],e['column'],e['phase'],e['statement']]
        if input_inventory:
            identity.append(callee_reuse['origin_input_snapshot_sha256'] if reused_caller else input_inventory['sha256'])
        e['point_id']=hashlib.sha256(json.dumps(identity).encode()).hexdigest()
    try:native_raw=json.loads((output/'native-result.json').read_text())
    except (ValueError,OSError):native_raw=None
    proof_graph=proof_dependencies.audit(native_raw)
    raw=native_raw if isinstance(native_raw,dict) else {}
    successful=engine_code==0 and not timed_out and not changed
    native_query=raw.get('program_point_query') or {}
    point_complete=successful and (not demand or (
        structure_complete and native_query.get('schema')=='qcp.demand-query.v1'
        and native_query.get('point_analysis_complete') is True))
    complete=successful and (not demand or native_query.get('function_execution_complete') is True)
    observation_error=None
    if demand:
        selected=[e for e in selected if e['paths']]
        if successful and point_complete:
            observation_error=point_cache.observation_error(native_query, selected)
            if observation_error:
                point_complete=complete=False
    vcs=dependencies(raw)
    dependency_error=None if proof_graph['valid'] else 'Invalid native proof dependency graph'
    if dependency_error:
        point_complete=complete=False
    def same_line(vc):
        location=vc.get('source_location') or vc
        filename=location.get('file') or location.get('fileName')
        return (location.get('line')==args.line and filename is not None
                and Path(filename).resolve()==source)
    if demand:
        status=('input_changed' if changed else 'partial' if timed_out else
                'execution_error' if engine_code!=0 or observation_error else 'dependency_error' if dependency_error else 'incomplete' if not point_complete else
                'conditional' if selected and native_query.get('target_reached') else
                'unreachable' if slice_data and slice_data['targets'] else 'not_reached')
    else:
        status=('input_changed' if changed else 'partial' if timed_out else
                'execution_error' if engine_code!=0 else 'dependency_error' if dependency_error else
                'available' if selected and complete else 'not_reached')
    structural_dependencies=slice_data['proof_dependencies'] if slice_data else []
    if demand and not complete:
        structural_dependencies=[*structural_dependencies,
            {'kind':'function_postcondition','status':'not_generated'},
            {'kind':'unexecuted_suffix','status':'not_analyzed'}]
    result=dict(schema='qcp.program-point-query.v1',status=status,
        source_sha256=original_hash,function=args.function,line=args.line,column=args.column,
        position=args.position,pending_mode=args.pending_mode,
        states=selected,related_vcs=[v for v in vcs if same_line(v)],
        dependencies=vcs,dependency_scope=('Emitted prefix obligations; structural_dependencies retain ungenerated loop/callee/suffix proof work.' if demand else
                                        'Conservative whole-function obligations, including later loop/return obligations.'),
        dependencies_complete=complete,execution_complete=complete,engine_returncode=engine_code,
        point_analysis_complete=point_complete,native_query=native_query if demand else None,
        observation_error=observation_error,
        proof_dependency_graph=proof_graph,proof_dependency_error=dependency_error,
        execution_scope='program_point' if demand else 'whole_function',structure_requested=needs_structure,
        structure_sha256=structure_hash,
        structure_complete=structure_complete,structure_returncode=structure_code,structure_error=structure_error,
        structural_dependencies=structural_dependencies,
        structural_dependency_proofs_complete=False,
        input_snapshot_sha256=input_inventory['sha256'] if input_inventory else None,
        include_versions_verified=bool(input_inventory and not input_changes),
        changed_inputs=input_changes,
        timed_out=timed_out,wall_seconds=time.monotonic()-started,
        proof_status='not_claimed',path_coverage=('complete_for_point_under_declared_summaries' if demand and point_complete else
                                               'complete_analysis' if complete else 'partial_analysis'),
        assumptions=['Declared function entry preconditions',
                     'Reached loop invariants, subject to their entry/preservation VCs',
                     'Callee contracts; their implementation bodies are not verified by this function-only query',
                     *(['Updater semantic correctness for returned NL; this query does not independently prove model replies']
                       if args.update_mode!='gradual' else []),
                     *(['Updater declares complete semantic cache dependencies'] if cache and config is not None else [])],
        nl_mode=args.update_mode,update_policy=args.update_policy,updater=provider,
        selection='All emitted operations and paths at the requested source position; no first-path selection.',
        artifacts={'events':'states.jsonl','native_result':'native-result.json','execution':'execution.txt','stderr':'stderr.log',
                   **({'structure':'structure.json','control_slice':'control-slice.json',
                       'input_snapshot':'input-snapshot.json',
                       'structure_stderr':'structure-stderr.log'} if needs_structure else {})})
    if args.branch_jobs>1 and 'branch_executor' in locals():result['branch_execution']=branch_executor.receipt
    phase_timing['execution']['native_executed']=bool(engine_code is not None and not reused_caller)
    if 'process_started' in phase_timing['execution']['owned']:
        phase_timing['execution']['native_executed']=phase_timing['execution']['owned']['process_started']
    if native_session is not None and native_session.receipt and native_session.receipt.get('native_executed') is False:
        phase_timing['execution']['native_executed']=False
    if reused_caller:phase_timing['execution']['kind']='projected_observation_reuse'
    result['execution_timing']=phase_timing
    if callee_reuse is not None:
        result['unexecuted_literal_reuse' if args.reuse_unexecuted_literals else 'callee_body_reuse']=callee_reuse
        if reused_caller:
            result['assumptions']+=callee_reuse['assumptions']
    if args.path_updater_jobs>1:
        result['path_updater_scheduling']=dict(local_limit=args.path_updater_jobs,
            global_limit=int(env.get('QCP_UPDATER_LIMIT_JOBS',str(args.updater_jobs))),
            request_application_order='original_native_path_order',native_state_restored=False,
            scope='Independent precise paths within one operation; pending, fragments and non-leaf paths retain serial rules')
    if cache:
        cache_receipt.update(native_executed=phase_timing['execution']['native_executed'],
            structure_executed=structure_code is not None,
            updater_requests_executed=len(list((output/'updater').glob('*/request.json'))))
        if native_session is not None and native_session.receipt and native_session.receipt.get('native_executed') is False:
            cache_receipt['native_executed']=False
        result['cache']=cache_receipt
    if args.updater_cache_dir:
        runs=[json.loads(path.read_text()) for path in (output/'updater').glob('*/run.json')]
        result['updater_memo']=dict(schema='qcp.updater-transition-memo.v1',requests=len(runs),
            hits=sum(r.get('memo',{}).get('status')=='hit' for r in runs),
            adapter_calls=sum(r.get('memo',{}).get('adapter_executed') is True for r in runs),
            source_projection=cache.binding['updater_dependencies'].get('request_semantics') if cache else None,
            native_prefix_reexecuted=bool(engine_code is not None and not reused_caller and not (
                native_session and native_session.receipt and native_session.receipt.get('status')=='resumed')),
            pending_decisions_memoized=False,proof_status='not_claimed')
    if native_session is not None and native_session.receipt:
        result['continuation']=dict(native_session.receipt)
        if not point_complete or changed:
            native_session.close()
            result['continuation']['live']=False
    result=refresh_proof(result,cache)
    timed_out=result['timed_out'];status=result['status']
    if native_session and not result['point_analysis_complete']:
        native_session.close()
        if 'continuation' in result:result['continuation']['live']=False
    if not timed_out and (args.implementation_dependencies or 'implementation_dependencies' in result or
            'source_implementation_dependencies' in result):
        if cache:
            changes=cache.current_changes()
        else:
            try:
                changes=input_snapshot.changes(snapshot_dir,input_inventory) if input_inventory else []
                if digest(source)!=original_hash:changes.append(str(source))
                if digest(binary)!=binary_hash:changes.append(str(binary))
            except (OSError,ValueError):changes=['current_inputs_unavailable']
        if changes:
            result.update(status='input_changed',states=[],point_analysis_complete=False,
                execution_complete=False,dependencies_complete=False,include_versions_verified=False,
                changed_inputs=list(dict.fromkeys(result['changed_inputs']+changes)),path_coverage='partial_analysis')
            if native_session:native_session.close()
            if 'continuation' in result:result['continuation']['live']=False
        status=result['status']
        result['wall_seconds']=time.monotonic()-started
    save(output/'result.json',result)
    if cache:
        store_started=time.monotonic()
        try:
            # Its actual entry is a live native checkpoint with an earlier
            # observation history. Do not mislabel that as the ordinary
            # function-entry key until that history is part of persisted keys.
            stored=({'stored':False,'store_reason':'native_continuation_history_not_in_point_key'}
                if result.get('continuation',{}).get('status')=='resumed' else cache.store(result))
            if (args.reuse_callee_bodies or args.reuse_unexecuted_literals) and stored.get('stored'):
                import callee_body_reuse
                try:
                    callee_body_reuse.register(cache,stored)
                except (OSError,ValueError,KeyError,TypeError) as exc:
                    stored['callee_reuse_index_error']=str(exc)
        except (OSError,ValueError,KeyError,TypeError) as exc:stored={'stored':False,'store_reason':str(exc)}
        result['cache'].update(stored,store_seconds=time.monotonic()-store_started)
        result['wall_seconds']=time.monotonic()-started;save(output/'result.json',result)
    print(json.dumps(dict(status=status,states=len(selected),related_vcs=len(result['related_vcs']),
                         dependencies=len(vcs),output=str(output/'result.json')),ensure_ascii=False))
    return 124 if timed_out else 0 if status in {'available','conditional'} else 2


if __name__=='__main__':
    raise SystemExit(main())
