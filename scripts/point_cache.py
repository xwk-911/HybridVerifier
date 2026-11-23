"""Immutable point-result bundles with explicit input and oracle dependencies.

This stores an observed analysis, not a native continuation or a proof verdict.
The adapter's declaration of complete semantic dependencies is a trust interface.
"""
from __future__ import annotations

from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time
import uuid

import input_snapshot
import proof_dependencies
from hybrid_update_protocol import content_hash

SCHEMA = 'qcp.point-cache.v1'
RUNTIME_FILES = ('query_program_point.py', 'point_cache.py', 'proof_dependencies.py', 'input_snapshot.py',
                 'implementation_dependencies.py',
                 'source_body_dependencies.py', 'external_body_graph.py', 'callee_body_reuse.py', 'unexecuted_literal_reuse.py', 'callee_interface_projection.py',
                 'updater_memo.py',
                 'native_branch.py', 'boundary_coordinator.py', 'hybrid_boundary_protocol.py',
                 'native_continuation.py', 'native_checkpoint_cache.py', 'query_sequence.py', 'literal_edit_continuation.py', 'statement_edit_continuation.py', 'condition_edit_continuation.py',
                 'program_structure.py', 'run_symexec.py', 'hybrid_update_protocol.py',
                 'hybrid_updater_config.py', 'hybrid_updater.py', 'hybrid_updater_batches.py',
                 'hybrid_updater_checkpoint.py', 'updater_resume.py', 'hybrid_updater_limit.py', 'adaptive_execution.py',
                 'hybrid_nl_log.py')
GENERATED_ENV = {'QCP_INPUT_SNAPSHOT_DIR', 'QCP_INPUT_SNAPSHOT_MODE',
    'QCP_NATIVE_CONTINUATION_FD',
    'QCP_UPDATER_INPUT_SNAPSHOT_SHA256', 'QCP_UPDATER_ANALYSIS_ID', 'QCP_UPDATER_RECORDS',
    'QCP_UPDATER_SOURCE_SHA256', 'QCP_UPDATER_ENGINE_SHA256', 'QCP_UPDATER_CONFIG',
    'QCP_QUERY_FILE', 'QCP_QUERY_LINE', 'QCP_QUERY_COLUMN', 'QCP_QUERY_POSITION',
    'QCP_HYBRID_NL_CHECK', 'QCP_HYBRID_NL_UPDATE', 'QCP_HYBRID_NL_UPDATE_CMD',
    'QCP_HYBRID_NL_SOURCE_FILE', 'QCP_HYBRID_UPDATE_POLICY',
    'QCP_HYBRID_PENDING_MODE'}
GENERATED_ENV |= {'QCP_UPDATER_MEMO_CONTEXT', 'QCP_UPDATER_MEMO_CONTEXT_SHA256'}
ARTIFACTS = ('result.json', 'native-result.json', 'states.jsonl', 'execution.txt',
             'stderr.log', 'structure.json', 'structure-stderr.log', 'control-slice.json','cache-context.json')


def changed_context_keys(before,after,prefix=''):
    if isinstance(before,dict) and isinstance(after,dict):
        result=[]
        for key in sorted(before.keys()|after.keys()):
            path=prefix+'.'+key
            result.extend([path.lstrip('.')] if key not in before or key not in after else
                          changed_context_keys(before[key],after[key],path))
        return result
    if isinstance(before,list) and isinstance(after,list) and len(before)==len(after):
        return [p for i,(a,b) in enumerate(zip(before,after))
                for p in changed_context_keys(a,b,prefix+'.'+str(i))]
    return [] if before==after else [prefix.lstrip('.')]


def version(path, *, base=None, optional=False):
    """Keep the lookup spelling as well as its resolved content identity."""
    path=Path(path)
    if not path.is_absolute():path=(base or Path.cwd())/path
    requested=str(path)
    try:
        resolved=str(path.resolve(strict=True))
        with input_snapshot.regular_input(path) as stream:
            digest=hashlib.sha256();size=0
            for chunk in iter(lambda: stream.read(65536),b''):
                digest.update(chunk);size+=len(chunk)
        return dict(requested=requested,resolved=resolved,bytes=size,sha256=digest.hexdigest())
    except FileNotFoundError:
        if not optional:raise
        return dict(requested=requested,resolved=None,bytes=None,sha256=None)


def adapter_dependencies(path, config, env, cwd):
    if path is None:
        raise ValueError('Mixed-mode caching requires --cache-updater-dependencies with a complete semantic dependency declaration')
    path=Path(path).absolute()
    declared=version(path)
    with input_snapshot.regular_input(path) as stream:raw=stream.read(1024*1024+1)
    if len(raw)>1024*1024 or hashlib.sha256(raw).hexdigest()!=declared['sha256']:
        raise ValueError('Updater dependency declaration changed or exceeds one MiB')
    declaration=json.loads(raw)
    if (not isinstance(declaration,dict) or not {'schema','complete','files','executables'} <= set(declaration)
            or set(declaration)-{'schema','complete','files','executables','request_semantics'}
            or ('request_semantics' in declaration and declaration['request_semantics'] not in ('static-context-transition.v1','static-context-statement-transition.v1','contract-context-transition.v1','static-context-condition-transition.v1'))
            or declaration['schema']!='qcp.updater-cache-dependencies.v1'
            or declaration['complete'] is not True
            or not isinstance(declaration['files'],list)
            or not isinstance(declaration['executables'],list)
            or any(not isinstance(s,str) or not s or '\0' in s for s in declaration['executables'])):
        raise ValueError('Invalid complete updater cache dependency declaration')
    effective={**env,**config['env']}
    executables=[]
    for name in dict.fromkeys([config['command'][0],*declaration['executables']]):
        search=os.pathsep.join(str(Path(p) if Path(p).is_absolute() else cwd/p)
                               for p in effective.get('PATH',os.defpath).split(os.pathsep))
        candidate=Path(name) if Path(name).is_absolute() else cwd/name
        located=(str(candidate) if os.access(candidate,os.X_OK) else None) if os.sep in name else shutil.which(name,path=search)
        if not located:raise ValueError('Updater dependency executable is unavailable: '+name)
        executables.append({'name':name,'file':version(located,base=cwd)})
    files=[]
    for dependency in declaration['files']:
        if isinstance(dependency,str) and dependency and '\0' not in dependency:
            files.append(version(dependency,base=path.parent,optional=True));continue
        if (not isinstance(dependency,dict) or set(dependency)!={'path','ignore_json_keys'}
                or not isinstance(dependency['path'],str) or not dependency['path'] or '\0' in dependency['path']
                or not isinstance(dependency['ignore_json_keys'],list)
                or any(not isinstance(k,str) or not k for k in dependency['ignore_json_keys'])
                or len(set(dependency['ignore_json_keys']))!=len(dependency['ignore_json_keys'])):
            raise ValueError('Invalid updater semantic file dependency')
        requested=Path(dependency['path'])
        if not requested.is_absolute():requested=path.parent/requested
        try:
            resolved=str(requested.resolve(strict=True))
            with input_snapshot.regular_input(requested) as stream:document=json.load(stream)
            if not isinstance(document,dict):raise ValueError('Projected updater dependency must be a JSON object')
            semantic_hash=content_hash({k:v for k,v in document.items() if k not in dependency['ignore_json_keys']})
        except FileNotFoundError:resolved=None;semantic_hash=None
        files.append(dict(requested=str(requested),resolved=resolved,
            ignore_json_keys=dependency['ignore_json_keys'],semantic_sha256=semantic_hash))
    # Also bind literal file arguments, even if a declaration omitted the adapter.
    for word in config['command'][1:]:
        candidate=Path(word) if Path(word).is_absolute() else cwd/word
        if candidate.is_file() and str(candidate) not in {v['requested'] for v in files}:
            files.append(version(candidate))
    if version(path)!=declared:raise ValueError('Updater dependency declaration changed while reading')
    return dict(declaration=declared,files=files,executables=executables,
                **({'request_semantics':declaration['request_semantics']} if 'request_semantics' in declaration else {}),
                trust='Adapter declares all semantic file/executable inputs; process environment is separately bound')


def binding(*, source, binary, cwd, flags, extra, selection, provider, config,
            env, adapter_declaration, proof_dependencies, config_path=None,resolved_config_path=None):
    runtime=Path(__file__).resolve().parent
    scripts=[version(runtime/name) for name in RUNTIME_FILES]
    project=[]
    for parent in source.parents:
        if parent.name=='QCP_examples':
            project.append(version(parent.parent/'run-example-linux.sh',optional=True));break
    oracle=None if config is None else adapter_dependencies(adapter_declaration,config,env,cwd)
    resolved=None
    if resolved_config_path is not None:
        descriptor=version(resolved_config_path)
        # Generated paths differ by output directory; the actual bytes read by
        # the bridge are semantic dependencies nonetheless.
        resolved={k:descriptor[k] for k in ('bytes','sha256')}
    return dict(schema=SCHEMA,source=version(source),engine=version(binary),cwd=str(cwd),
        flags=flags,extra=extra,selection=selection,provider=provider,
        updater_config_file=version(config_path) if config_path else None,
        resolved_updater_config=resolved,
        updater_dependencies=oracle,proof_dependencies=[version(p,optional=True) for p in proof_dependencies],
        environment_sha256=content_hash({k:v for k,v in env.items() if k not in GENERATED_ENV}),
        runtime=scripts,python={'version':sys.version,'executable':version(sys.executable)},project=project)


def _json(path):
    return json.loads(path.read_text())


def _write(path,value):
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')


def _files(folder):
    result={}
    for path in sorted(folder.rglob('*')):
        if path.is_symlink():raise ValueError('A cached artifact cannot be a symlink')
        if path.is_file():
            with input_snapshot.regular_input(path) as stream:
                digest=hashlib.sha256()
                for chunk in iter(lambda:stream.read(65536),b''):digest.update(chunk)
                result[str(path.relative_to(folder))]=digest.hexdigest()
        elif not path.is_dir():raise ValueError('A cached artifact must be a regular file')
    return result


def observation_error(receipt, events):
    """Check operation arrivals, not a proof of per-path native refinement."""
    if not isinstance(receipt, dict) or receipt.get('schema') != 'qcp.demand-query.v1':
        return 'Missing native point observation receipt'
    count = receipt.get('observations')
    reached = receipt.get('target_reached')
    if type(count) is not int or count < 0 or type(reached) is not bool:
        return 'Invalid native point observation count or reachability'
    arrivals = sum(bool(event.get('paths')) for event in events)
    if count != arrivals or reached != (count > 0):
        return 'Native point observation count/reachability disagrees with selected journal events'
    return None


def _valid_result(result,raw):
    graph=proof_dependencies.audit(raw)
    if not graph['valid'] or result.get('proof_dependency_graph')!=graph:
        return False
    expected=[*(raw.get('manual_obligations') or []),
              *((raw.get('hybrid_verification') or {}).get('HybridObligation') or [])]
    return (result.get('schema')=='qcp.program-point-query.v1'
        and result.get('status') in {'available','conditional'}
        and result.get('point_analysis_complete') is True
        and result.get('proof_status')=='not_claimed'
        and result.get('structural_dependency_proofs_complete') is False
        and result.get('include_versions_verified') is True
        and result.get('changed_inputs')==[] and result.get('timed_out') is False
        and result.get('observation_error') is None
        and (result.get('execution_scope') != 'program_point' or
             observation_error(raw.get('program_point_query'), result.get('states', [])) is None)
        and result.get('dependencies')==expected)


def _valid_structure(result,folder):
    if not result.get('structure_requested'):
        return True
    expected=result.get('structure_sha256')
    try:
        return (isinstance(expected,str) and len(expected)==64
                and not set(expected)-set('0123456789abcdef')
                and version(folder/'structure.json')['sha256']==expected)
    except (OSError,ValueError):
        return False


class PointCache:
    def __init__(self,root,make_binding,output,deadline=None):
        self.root=Path(root).resolve();self.output=output
        if self.root==output or self.root in output.parents or output in self.root.parents:
            raise ValueError('Cache and output directories must be separate trees')
        self.make_binding=make_binding;self.binding=make_binding();self.key=content_hash(self.binding)
        self.deadline=deadline
        self.root.mkdir(parents=True,exist_ok=True,mode=0o700)
        (self.root/'locks').mkdir(exist_ok=True)
        (self.root/'entries').mkdir(exist_ok=True)
        self.entry=self.root/'entries'/self.key

    @contextmanager
    def lock(self):
        import fcntl
        with (self.root/'locks'/(self.key+'.lock')).open('a+b') as stream:
            while True:
                if self.deadline is not None and time.monotonic()>=self.deadline:
                    raise TimeoutError('Point-cache lock exceeded the query deadline')
                try:fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB);break
                except BlockingIOError:time.sleep(0.005)
            try:yield
            finally:fcntl.flock(stream,fcntl.LOCK_UN)

    def load(self):
        receipt={'schema':SCHEMA,'key':self.key,'status':'miss'}
        with self.lock():
            if not self.entry.exists():return None,{**receipt,'reason':'no_entry'}
            try:
                meta=_json(self.entry/'entry.json')
                if (meta.get('schema')!=SCHEMA or meta.get('key')!=self.key
                        or meta.get('binding')!=self.binding
                        or meta.get('entry_sha256')!=content_hash({k:v for k,v in meta.items() if k!='entry_sha256'})):
                    raise ValueError('entry_binding')
                artifacts=self.entry/'artifacts'
                allowed={*ARTIFACTS,'input-snapshot.json','inputs-cache','cache-origin'}
                if {p.name for p in artifacts.iterdir()}!=allowed:raise ValueError('artifact_layout')
                if _files(artifacts)!=meta['files']:raise ValueError('artifact_integrity')
                record=_json(artifacts/'input-snapshot.json');directory=record.pop('directory')
                if directory!='inputs-cache' or record.get('lookups_version')!=2:
                    raise ValueError('input_snapshot_version')
                changed=input_snapshot.changes(artifacts/directory,record)
                if changed:return None,{**receipt,'reason':'input_dependencies_changed','changed':changed}
                result=_json(artifacts/'result.json');raw=_json(artifacts/'native-result.json')
                if not _valid_result(result,raw):raise ValueError('result_or_vc_ledger')
                if not _valid_structure(result,artifacts):raise ValueError('structure_observation')
                if self.make_binding()!=self.binding:raise ValueError('context_changed_during_lookup')
                with tempfile.TemporaryDirectory(prefix='.cache-restore-',dir=self.output) as temp:
                    restored=Path(temp)/'artifacts';shutil.copytree(artifacts,restored)
                    if (_files(restored)!=meta['files'] or input_snapshot.changes(restored/directory,record)
                            or self.make_binding()!=self.binding):
                        raise ValueError('dependencies_changed_during_restore')
                    for path in restored.iterdir():path.replace(self.output/path.name)
                return result,{**receipt,'status':'hit','reason':'recorded_dependencies_match',
                    'entry_sha256':meta['entry_sha256'],'origin_analysis_wall_seconds':result['wall_seconds'],
                    'origin_updater_requests':meta['origin_updater_requests'],
                    'created_epoch':meta['created_epoch'],'native_executed':False,
                    'structure_executed':False,'updater_requests_executed':0,'origin':'cache-origin'}
            except (OSError,ValueError,KeyError,TypeError) as exc:
                return None,{**receipt,'reason':'invalid_entry','detail':str(exc)}

    def current_changes(self):
        try:
            changed=changed_context_keys(self.binding,self.make_binding())
            record=_json(self.output/'input-snapshot.json');directory=record.pop('directory')
            return changed+input_snapshot.changes(self.output/directory,record)
        except (OSError,ValueError,KeyError,TypeError):return ['current_context_unavailable']

    def store(self,result):
        if (result.get('callee_body_reuse',{}).get('status')=='hit' or
                result.get('unexecuted_literal_reuse',{}).get('status')=='hit'):
            return {'stored':False,'store_reason':'projected_observation_keeps_original_provenance'}
        if result.get('point_analysis_complete') is not True:
            return {'stored':False,'store_reason':'incomplete_analysis'}
        if not _valid_result(result,_json(self.output/'native-result.json')):
            return {'stored':False,'store_reason':'incomplete_or_unbound_analysis'}
        if not _valid_structure(result,self.output):
            return {'stored':False,'store_reason':'structure_observation_changed'}
        if self.make_binding()!=self.binding:
            return {'stored':False,'store_reason':'context_changed_during_execution'}
        record=_json(self.output/'input-snapshot.json');directory=record.pop('directory')
        if record.get('lookups_version')!=2 or input_snapshot.changes(self.output/directory,record):
            return {'stored':False,'store_reason':'input_dependencies_changed'}
        staging=Path(tempfile.mkdtemp(prefix='.staging-',dir=self.root))
        try:
            artifacts=staging/'artifacts';artifacts.mkdir()
            for name in ARTIFACTS:shutil.copy2(self.output/name,artifacts/name)
            if not _valid_structure(_json(artifacts/'result.json'),artifacts):
                return {'stored':False,'store_reason':'structure_observation_changed_during_store'}
            shutil.copytree(self.output/directory,artifacts/'inputs-cache')
            _write(artifacts/'input-snapshot.json',{**record,'directory':'inputs-cache'})
            origin=artifacts/'cache-origin';origin.mkdir()
            shutil.copy2(self.output/'request.json',origin/'request.json')
            if (self.output/'updater').exists():shutil.copytree(self.output/'updater',origin/'updater')
            meta=dict(schema=SCHEMA,key=self.key,binding=self.binding,files=_files(artifacts),
                      created_epoch=time.time(),origin_updater_requests=len(list((origin/'updater').glob('*/request.json'))))
            meta['entry_sha256']=content_hash(meta);_write(staging/'entry.json',meta)
            if self.make_binding()!=self.binding or input_snapshot.changes(artifacts/'inputs-cache',record):
                return {'stored':False,'store_reason':'dependencies_changed_during_store'}
            with self.lock():
                if self.entry.exists():
                    retired=self.root/'retired';retired.mkdir(exist_ok=True)
                    self.entry.rename(retired/(self.key+'-'+uuid.uuid4().hex))
                staging.rename(self.entry)
            return {'stored':True,'entry_sha256':meta['entry_sha256']}
        finally:
            if staging.exists():shutil.rmtree(staging)
