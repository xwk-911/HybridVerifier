"""Transition-only NL memoization with a deliberately projected source context.

C always executes. Pending decisions are never memoized. An adapter must opt in
by declaring that version/analysis identifiers and hidden source reads are not
semantic inputs beyond the declared files and the effective transition request.
"""
from __future__ import annotations

import copy
import errno
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile
import time

import input_snapshot
import point_cache
from hybrid_update_protocol import content_hash, validate_request, response_for

POLICY='static-context-transition.v1'
STATEMENT_POLICY='static-context-statement-transition.v1'
CONTRACT_POLICY='contract-context-transition.v1'
CONDITION_POLICY='static-context-condition-transition.v1'
SCHEMA='qcp.updater-transition-memo.v1'
IDENT=rb'[A-Za-z_][A-Za-z_0-9]*'
LHS=IDENT+rb'(?:\s*(?:->|\.)\s*'+IDENT+rb'|\s*\[\s*(?:'+IDENT+rb'|[0-9]+)\s*\])*'
ASSIGN=re.compile(rb'\s*'+LHS+rb'\s*=\s*(?P<value>-?[0-9]+)\s*;\s*\Z')
RETURN=re.compile(rb'\s*return\s+(?P<value>-?[0-9]+)\s*;\s*\Z')


def physical_lines(raw):
    parts=raw.split(b'\n')
    return [part+b'\n' for part in parts[:-1]]+([parts[-1]] if parts[-1] else [])


def read_json(path,limit=32*1024*1024):
    if Path(path).is_symlink():raise ValueError('Memo metadata cannot be a symlink')
    with input_snapshot.regular_input(path) as stream:raw=stream.read(limit+1)
    if len(raw)>limit:raise ValueError('Memo metadata exceeds its size limit')
    return json.loads(raw)


def write_json(path,value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    fd,name=tempfile.mkstemp(prefix='.'+path.name+'-',dir=path.parent)
    try:
        with os.fdopen(fd,'w') as stream:json.dump(value,stream,ensure_ascii=False,indent=2)
        Path(name).replace(path)
    finally:Path(name).unlink(missing_ok=True)


def protected_statement_ranges(function,source,lines,offsets):
    """A declaration may also own synthesized simple initializer nodes.

    Those nodes share source bytes with the declaration and must never make
    type/name/initializer bytes disappear from static semantic dependencies.
    """
    def offset(loc):
        if not isinstance(loc,dict) or loc.get('file')!=str(source):raise ValueError('Foreign protected range')
        line,column=loc.get('line'),loc.get('column')
        if (type(line)!=int or not 1<=line<=len(lines) or type(column)!=int or
                not 0<=column<=len(lines[line-1])):raise ValueError('Invalid protected range')
        return offsets[line-1]+column
    ranges=[]
    for node in function['nodes']:
        statement=node.get('statement')
        if node.get('kind')!='normal' or not statement or statement.get('kind')==0:continue
        try:a,b=offset(statement.get('start')),offset(statement.get('end'))
        except ValueError:continue
        if a<b:ranges.append((a,b))
    return ranges


def source_projection(raw,structure,source,policy=POLICY,selected=None):
    """Only literal RHS/return values in parser-owned simple C statements.

    Types, declarations (including initializers), annotations, contracts,
    conditions, macros, includes and all other bytes are retained exactly.
    The actual parsed program and current transition keep their real values.
    """
    if (structure.get('schema')!='qcp.program-structure.v1'
            or structure.get('complete_translation_unit') is not True):
        raise ValueError('Complete native program structure required for memo context')
    if policy==CONDITION_POLICY:
        from condition_edit_continuation import projection as project
        # The condition policy keeps all non-header code in every function.
        projected=raw
        ranges=[]
        try:
            for function in structure['functions']:
                ranges.extend(project(raw,structure,source,function['name'])['ranges'].values())
        except ValueError as exc:
            digest=hashlib.sha256(raw).hexdigest()
            return dict(policy=policy,text=raw.decode(),sha256=digest,ranges=[],
                        original_sha256=digest,condition_projection_available=False,fallback_reason=str(exc))
        for item in sorted(ranges,key=lambda e:e['offset'],reverse=True):
            a=item['offset'];projected=projected[:a]+b'QCP_FUTURE_IF;'+projected[a+item['width']:]
        return dict(policy=policy,text=projected.decode(),sha256=hashlib.sha256(projected).hexdigest(),
                    ranges=[[e['offset'],e['offset']+e['width']] for e in ranges],original_sha256=hashlib.sha256(raw).hexdigest())
    if policy==CONTRACT_POLICY:
        from callee_interface_projection import project
        try:
            value=project(raw,structure,source,selected)
        except ValueError as exc:
            # Unsupported projection still permits ordinary current execution
            # with its complete raw background; it cannot share an edited key.
            digest=hashlib.sha256(raw).hexdigest()
            return dict(policy=policy,text=raw.decode('utf-8'),sha256=digest,
                        ranges=[],original_sha256=digest,callee_projection_available=False,
                        fallback_reason=str(exc))
        return dict(policy=policy,text=value['text'],sha256=value['source_sha256'],
                    ranges=value['ranges'],original_sha256=hashlib.sha256(raw).hexdigest(),
                    callee_projection_available=True)
    lines=physical_lines(raw);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    def offset(loc):
        if not isinstance(loc,dict) or Path(loc.get('file','')).resolve()!=source:
            raise ValueError('Foreign projection location')
        line,column=loc.get('line'),loc.get('column')
        if type(line) is not int or not 1<=line<=len(lines) or type(column) is not int or not 0<=column<=len(lines[line-1]):
            raise ValueError('Invalid native source projection location')
        return offsets[line-1]+column
    ranges=set()
    for function in structure['functions']:
        if function.get('complete') is not True:raise ValueError('Incomplete function projection')
        protected=protected_statement_ranges(function,source,lines,offsets) if policy==STATEMENT_POLICY else []
        for node in function['nodes']:
            statement=node.get('statement')
            if node.get('kind') not in {'normal','return'} or not statement:continue
            if not statement.get('start') or not statement.get('end'):continue
            try:start,end=offset(statement['start']),offset(statement['end'])
            except ValueError:continue # Included files keep their full byte dependencies.
            if not start<end:continue
            if policy==STATEMENT_POLICY:
                if node['kind']=='normal' and statement.get('kind')==0:
                    a,b=statement['start'],statement['end']
                    if (a['line']==b['line'] and not lines[a['line']-1][:a['column']].strip(b' \t\r\n')
                            and not lines[b['line']-1][b['column']:].strip(b' \t\r\n')
                            and end-start<=8192 and not any(start<d and c<end for c,d in protected)):
                        ranges.add((start,end))
                continue
            fragment=raw[start:end]
            pattern=RETURN if node['kind']=='return' else ASSIGN
            match=pattern.fullmatch(fragment)
            if match:ranges.add((start+match.start('value'),start+match.end('value')))
    ordered=sorted(ranges)
    if any(a[1]>b[0] for a,b in zip(ordered,ordered[1:])):raise ValueError('Overlapping source projection ranges')
    projected=raw
    for start,end in reversed(ordered):projected=projected[:start]+(b'QCP_RUNTIME_SIMPLE;' if policy==STATEMENT_POLICY else b'QCP_RUNTIME_INT')+projected[end:]
    return dict(policy=policy,text=projected.decode('utf-8'),sha256=hashlib.sha256(projected).hexdigest(),
                ranges=[list(pair) for pair in ordered],original_sha256=hashlib.sha256(raw).hexdigest())


def prepare(root,folder,inventory,structure,source,binding):
    root=Path(root).resolve();source=source.resolve()
    if inventory.get('lookups_version')!=2:raise ValueError('Updater memo requires complete v2 input lookups')
    policy=binding['updater_dependencies'].get('request_semantics')
    if policy not in (POLICY,STATEMENT_POLICY,CONTRACT_POLICY,CONDITION_POLICY):
        raise ValueError('Updater transition cache requires an explicit '+POLICY+' dependency declaration')
    if input_snapshot.changes(folder,inventory):raise ValueError('Memo inputs changed during preparation')
    def inputs(value):
        if isinstance(value,dict):
            if isinstance(value.get('requested'),str):yield Path(value['requested'])
            for item in value.values():yield from inputs(item)
        elif isinstance(value,list):
            for item in value:yield from inputs(item)
    for path in [*(Path(e['path']) for e in inventory['files']),*inputs(binding)]:
        if any(root==p or root in p.parents for p in (path.absolute(),path.resolve())):
            raise ValueError('Updater memo tree must not contain native or adapter inputs')
    for name in ('inputs','contexts','entries'):
        path=root/name
        if path.is_symlink() or (path.exists() and not path.is_dir()):
            raise ValueError('Updater memo storage must use owned directories')
    entry=next(e for e in inventory['files'] if Path(e['path'])==source)
    raw=(folder/entry['snapshot']).read_bytes()
    projection=source_projection(raw,structure,source,policy,binding['selection']['function'])
    if projection['original_sha256']!=entry['sha256']:raise ValueError('Memo source bytes are not the captured source')
    # Keep every native/lookup input in a stable, independently checked tree.
    frozen=root/'inputs'/inventory['sha256']
    frozen.parent.mkdir(parents=True,exist_ok=True)
    if not frozen.exists():
        temporary=Path(tempfile.mkdtemp(prefix='.inputs-',dir=frozen.parent))
        try:
            shutil.copytree(folder,temporary/'capture')
            if input_snapshot.inventory(temporary/'capture')!=inventory:raise ValueError('Memo capture changed while copying')
            try:(temporary/'capture').rename(frozen)
            except OSError as exc:
                if exc.errno not in {errno.EEXIST,errno.ENOTEMPTY}:raise
        finally:shutil.rmtree(temporary)
    if input_snapshot.changes(frozen,inventory):raise ValueError('Memo captured inputs changed')
    semantic=copy.deepcopy(binding)
    for key in ('line','column','position','deadline'):semantic['selection'].pop(key,None)
    semantic['source']={**semantic['source'],'sha256':projection['sha256'],'bytes':len(projection['text'].encode())}
    semantic_inventory=copy.deepcopy(inventory);semantic_inventory.pop('sha256')
    for item in semantic_inventory['files']:
        if Path(item['path'])==source:
            item.update(sha256=projection['sha256'],bytes=len(projection['text'].encode()))
    context=dict(schema=SCHEMA,source=str(source),projection=projection,inventory=inventory,
        inventory_directory=str(frozen),semantic_binding=semantic,semantic_inventory=semantic_inventory,
        structure_sha256=content_hash(structure))
    key=content_hash(context);path=root/'contexts'/(key+'.json')
    if path.exists():
        if read_json(path)!=context:raise ValueError('Memo context content differs from its identifier')
    else:write_json(path,context)
    return path,hashlib.sha256(path.read_bytes()).hexdigest()


def numbered(raw,line):
    lines=[line.decode('utf-8') for line in physical_lines(raw)]
    first=max(1,line-80);last=line+80 if line>0 else 160
    if len(raw)<=48*1024:first=1;last=len(lines)
    return ''.join(f'{i:4d} | '+item for i,item in enumerate(lines,1) if first<=i<=last)


class TransitionMemo:
    def __init__(self,root,path,expected,config,env,cwd):
        self.root=Path(root).resolve();self.path=Path(path);self.config=config;self.env=env;self.cwd=Path(cwd)
        with input_snapshot.regular_input(path) as stream:raw=stream.read(32*1024*1024+1)
        if hashlib.sha256(raw).hexdigest()!=expected:raise ValueError('Memo context differs from its bound bytes')
        self.context=json.loads(raw)
        if self.context.get('schema')!=SCHEMA:raise ValueError('Unsupported updater memo context')
        self.verify()

    def verify(self):
        context=self.context
        if input_snapshot.changes(Path(context['inventory_directory']),context['inventory']):
            raise ValueError('Updater memo input snapshot changed')
        binding=context['semantic_binding'];dependencies=binding['updater_dependencies']
        from hybrid_updater_config import manifest
        if binding['provider']!=manifest(self.config):raise ValueError('Updater memo provider configuration changed')
        current=point_cache.adapter_dependencies(dependencies['declaration']['requested'],self.config,self.env,self.cwd)
        if current!=dependencies:raise ValueError('Updater memo adapter dependencies changed')
        for entry in binding['proof_dependencies']:
            if point_cache.version(entry['requested'],optional=True)!=entry:raise ValueError('Updater memo proof dependency changed')
        for entry in [binding['engine'],binding['python']['executable'],*binding['runtime'],*binding['project'],
                      *([binding['updater_config_file']] if binding['updater_config_file'] else [])]:
            if point_cache.version(entry['requested'],optional=True)!=entry:raise ValueError('Updater memo runtime/configuration changed')
        if binding['resolved_updater_config'] is not None:
            current=point_cache.version(self.env['QCP_UPDATER_CONFIG'])
            if {k:current[k] for k in ('bytes','sha256')}!=binding['resolved_updater_config']:
                raise ValueError('Updater memo resolved configuration bytes changed')

    def effective(self,request):
        validate_request(request);payload=request['payload'];context=self.context
        if payload['source_sha256']!=context['projection']['original_sha256'] or payload.get('input_snapshot_sha256')!=context['inventory']['sha256']:
            raise ValueError('Updater memo context belongs to a different source/input version')
        source=next(e for e in context['inventory']['files'] if e['path']==context['source'])
        raw=(Path(context['inventory_directory'])/source['snapshot']).read_bytes()
        original=numbered(raw,payload['source_line'])
        projected_raw=context['projection']['text'].encode()
        # Use ORIGINAL window bounds: crossing the native 48 KiB threshold or
        # a larger placeholder must not silently expand the original window.
        projected_lines=[line.decode() for line in physical_lines(projected_raw)]
        first=max(1,payload['source_line']-80);last=payload['source_line']+80 if payload['source_line']>0 else 160
        if len(raw)<=48*1024:first=1;last=len(projected_lines)
        projected=''.join(f'{i:4d} | '+line for i,line in enumerate(projected_lines,1) if first<=i<=last)
        prefix='Original C program (context only):\n'+original+'\n'
        if not original or not payload['prompt'].startswith(prefix):
            raise ValueError('Native source context does not match its captured input')
        effective=copy.deepcopy(request)
        description=('full source context retained; callee body projection unavailable'
            if context['projection'].get('callee_projection_available') is False else
            'full source context retained; condition-header projection unavailable'
            if context['projection'].get('condition_projection_available') is False else
            'callee implementation bodies are omitted; only their contracts are assumed, bodies remain unproved'
            if context['projection']['policy']==CONTRACT_POLICY else
            'QCP_FUTURE_IF omits a branch header; actual guard events and path states remain below, not a premise'
            if context['projection']['policy']==CONDITION_POLICY else
            'QCP_RUNTIME_SIMPLE omits a source statement; actual executed events remain below, not a premise'
            if context['projection']['policy']==STATEMENT_POLICY else
            'QCP_RUNTIME_INT denotes an omitted runtime integer, not a premise')
        effective['payload']['prompt']=('Original C program (context only; '+description+'):\n'+projected+'\n'+payload['prompt'][len(prefix):])
        def nearby(lines):
            text=''.join(f"{'>' if i==payload['source_line'] else ' '} {i:4d} | "+line
                         for i,line in enumerate(lines,1)
                         if payload['source_line']-2<=i<=payload['source_line']+2)
            if text and not text.endswith('\n'):text+='\n'
            return text
        original_nearby=nearby([line.decode() for line in physical_lines(raw)])
        projected_nearby=nearby(projected_lines)
        marker='Source context (not an additional executed operation):\n'
        # Only replace this second renderer's known source window; the actual
        # executor statement and ordered fragment events remain untouched.
        old=marker+original_nearby
        if effective['payload']['prompt'].count(old)!=1:
            raise ValueError('Native nearby source context does not match captured input')
        effective['payload']['prompt']=effective['payload']['prompt'].replace(old,marker+projected_nearby,1)
        effective['input_sha256']=content_hash(effective['payload'])
        validate_request(effective)
        return effective

    def key(self,request):
        effective=self.effective(request)
        payload={k:v for k,v in effective['payload'].items() if k not in {'analysis_id','source_sha256','input_snapshot_sha256'}}
        return effective,dict(schema=SCHEMA,binding=self.context['semantic_binding'],
            inventory=self.context['semantic_inventory'],payload=payload)

    def load(self,request):
        effective,semantic=self.key(request);key=content_hash(semantic)
        receipt=dict(schema=SCHEMA,key=key,status='miss',proof_status='not_claimed',native_transition_executed=True)
        if request['payload']['pending']:
            return effective,semantic,None,{**receipt,'reason':'pending_decisions_require_current_adapter'}
        path=self.root/'entries'/(key+'.json')
        try:
            row=read_json(path)
            if (row.get('schema')!=SCHEMA or row.get('key')!=key or row.get('semantic')!=semantic
                    or row.get('integrity')!=content_hash({k:v for k,v in row.items() if k!='integrity'})):
                raise ValueError('Invalid memo entry binding/integrity')
            response=response_for(request,row['patch'])
            if response['patch'].get('frame_decisions'):raise ValueError('Pending proposal cannot be memoized')
            self.verify()
            return effective,semantic,response,{**receipt,'status':'hit','adapter_executed':False,
                'origin_request_id':row['origin_request_id'],'origin_input_sha256':row['origin_input_sha256']}
        except FileNotFoundError:return effective,semantic,None,{**receipt,'reason':'no_entry'}
        except (OSError,ValueError,KeyError,TypeError) as exc:
            return effective,semantic,None,{**receipt,'reason':'invalid_entry','detail':str(exc)}

    def store(self,request,semantic,patch):
        if request['payload']['pending'] or patch.get('frame_decisions'):
            return dict(stored=False,reason='pending_decisions_require_current_adapter')
        self.verify();key=content_hash(semantic)
        row=dict(schema=SCHEMA,key=key,semantic=semantic,patch=patch,
            origin_request_id=request['request_id'],origin_input_sha256=request['input_sha256'],created_epoch=time.time())
        row['integrity']=content_hash(row);write_json(self.root/'entries'/(key+'.json'),row)
        return dict(stored=True,key=key)
