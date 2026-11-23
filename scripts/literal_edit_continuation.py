"""A checked source-delta plan, never a deserialized symbolic state."""
import copy
import hashlib
import json
from pathlib import Path
import re
import shutil

import input_snapshot
from program_structure import ControlGraph
from updater_memo import physical_lines, POLICY, STATEMENT_POLICY

ASSIGN=re.compile(rb'\s*(?P<name>[A-Za-z_][A-Za-z_0-9]*)\s*=\s*(?P<value>0|[1-9][0-9]*)\s*;\s*\Z')
TEXT=re.compile(r'\(ps type 0\):\s*([A-Za-z_][A-Za-z_0-9]*)\s*=\s*([0-9]+)\s*;\s*\Z')

def read(path):
    with input_snapshot.regular_input(path) as stream:return json.load(stream)

def capture(output):
    record=read(output/'input-snapshot.json');directory=Path(record.pop('directory'))
    if not directory.is_absolute():directory=output/directory
    if input_snapshot.inventory(directory)!=record:raise ValueError('Source-edit input capture changed')
    structure_path=output/'structure.json'
    with input_snapshot.regular_input(structure_path) as stream:raw=stream.read()
    structure=json.loads(raw)
    return dict(inventory=record,directory=directory,structure=structure,
                structure_sha256=hashlib.sha256(raw).hexdigest())

def source_bytes(capture,source):
    entry=next(e for e in capture['inventory']['files'] if e['path']==str(source))
    with input_snapshot.regular_input(capture['directory']/entry['snapshot']) as stream:raw=stream.read(entry['bytes']+1)
    if len(raw)!=entry['bytes'] or hashlib.sha256(raw).hexdigest()!=entry['sha256']:raise ValueError('Captured source bytes changed')
    return raw

def projection(raw,structure,source,selected):
    if (structure.get('schema')!='qcp.program-structure.v1' or not structure.get('complete_translation_unit')
            or structure.get('analysis_mode')!='syntax_only'):raise ValueError('Complete current structure required')
    lines=physical_lines(raw);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    def offset(loc):
        if loc.get('file')!=str(source):raise ValueError('Foreign literal source location')
        line,column=loc.get('line'),loc.get('column')
        if type(line)!=int or not 1<=line<=len(lines) or type(column)!=int or not 0<=column<=len(lines[line-1]):
            raise ValueError('Invalid source literal location')
        return offsets[line-1]+column
    normalized=copy.deepcopy(structure);ranges={};found=0
    for function in normalized['functions']:
        ControlGraph(function)
        if function['name']!=selected:continue
        found+=1
        for node in function['nodes']:
            statement=node.get('statement')
            if node['kind']!='normal' or not statement or statement.get('calls'):continue
            try:start,end=offset(statement['start']),offset(statement['end'])
            except (KeyError,ValueError):continue
            match=ASSIGN.fullmatch(raw[start:end]);text=TEXT.fullmatch(statement['text'])
            if not match or not text:continue
            value=match['value'].decode();name=match['name'].decode()
            if int(value)>2147483647 or text.groups()!=(name,value):continue
            a,b=start+match.start('value'),start+match.end('value')
            key=node['id']
            if key in ranges:raise ValueError('Ambiguous literal source node')
            line=statement['start']['line'];column=statement['start']['column']
            isolated=(statement['end']['line']==line and node.get('end')==statement['end']
                and node.get('start')==statement['start']
                and not lines[line-1][:column].strip(b' \t\r\n')
                and not lines[line-1][statement['end']['column']:].strip(b' \t\r\n'))
            ranges[key]=dict(offset=a,width=b-a,before=int(value),line=line,column=column,isolated=isolated)
            if isolated:
                statement['end']['column']-=b-a
                node['end']['column']-=b-a
            statement['text']=f'(ps type 0): {name} = QCP_FUTURE_LITERAL;\n'
    if found!=1:raise ValueError('Ambiguous selected function')
    pairs=sorted((e['offset'],e['offset']+e['width']) for e in ranges.values())
    if any(a[1]>b[0] for a,b in zip(pairs,pairs[1:])):raise ValueError('Overlapping native literal ranges')
    masked=raw
    for a,b in reversed(pairs):masked=masked[:a]+b'QCP_FUTURE_LITERAL'+masked[b:]
    return dict(bytes=masked,structure=normalized,ranges=ranges)

def plan(engine,context,env,output,*,statement=False,condition=False):
    if not engine.capture_origin or not engine.context:raise ValueError('No source-bound native entry')
    old_binding,old_snapshot=engine.context;binding,snapshot=context
    def identity(value):
        value=copy.deepcopy(value)
        value['source'].pop('sha256');value['source'].pop('bytes')
        return value
    if identity(old_binding)!=identity(binding):raise ValueError('Non-source execution dependencies changed')
    if binding['selection']['update_mode']!='gradual':
        if (binding['updater_dependencies'].get('request_semantics')!=('static-context-condition-transition.v1' if condition else STATEMENT_POLICY if statement else POLICY) or
                not env.get('QCP_UPDATER_MEMO_CONTEXT')):
            raise ValueError('Edited mixed continuation requires the projected updater interface')
    source=Path(binding['source']['requested']).resolve()
    before=capture(engine.capture_origin);current=capture(output)
    if before['structure_sha256']!=engine.capture_structure_sha256:raise ValueError('Entry structure changed')
    if before['inventory']['sha256']!=old_snapshot or current['inventory']['sha256']!=snapshot:
        raise ValueError('Source-edit snapshot binding changed')
    def inventory_shape(value):
        value=copy.deepcopy(value);value.pop('sha256')
        for entry in value['files']:
            if entry['path']==str(source):entry.pop('sha256');entry.pop('bytes')
        return value
    if inventory_shape(before['inventory'])!=inventory_shape(current['inventory']):raise ValueError('Other native inputs/lookups changed')
    result=read(engine.capture_origin/'result.json')
    if not result.get('point_analysis_complete') or any(v.get('used_by')=='FrameRetention' for v in result['dependencies']):
        raise ValueError('Incomplete or versioned-retention entry cannot transfer')
    old_raw=source_bytes(before,source);new_raw=source_bytes(current,source)
    protocol=8 if condition else 6 if statement else engine.source_edit_protocol
    project=projection
    if condition:
        from condition_edit_continuation import projection as project
    elif statement:
        from statement_edit_continuation import projection as project
    if protocol<5 and len(old_raw)!=len(new_raw):raise ValueError('Source locations changed')
    old=project(old_raw,before['structure'],source,binding['selection']['function'])
    new=project(new_raw,current['structure'],source,binding['selection']['function'])
    if old['bytes']!=new['bytes'] or old['structure']!=new['structure'] or old['ranges'].keys()!=new['ranges'].keys():
        raise ValueError('Nonprojected code, interface or control structure changed')
    edits=[]
    for key,old_range in sorted(old['ranges'].items(),key=lambda pair:pair[1]['offset']):
        new_range=new['ranges'][key]
        if old_range['before']!=new_range['before']:
            if old_range['width']!=new_range['width'] and (protocol<5 or not old_range['isolated'] or not new_range['isolated']):
                raise ValueError('Changed literal width requires an isolated statement line')
            edits.append({**old_range,'after':new_range['before'],'new_width':new_range['width']})
    if not 1<=len(edits)<=64:raise ValueError('No bounded location-preserving literal delta')
    if condition and len(edits)!=1:raise ValueError('One future if-header per edited checkpoint transaction')
    if input_snapshot.changes(current['directory'],current['inventory']):raise ValueError('Current source inputs changed')
    receipt=dict(schema='qcp.native-condition-edit.v1' if condition else 'qcp.native-statement-edit.v1' if statement else 'qcp.native-literal-edit.v1',protocol=protocol,origin_source_sha256=old_binding['source']['sha256'],
        current_source_sha256=binding['source']['sha256'],origin_input_snapshot_sha256=old_snapshot,
        current_input_snapshot_sha256=snapshot,edits=edits,
        symbolic_state_deserialized=False,transfer_status='proposed',proof_status='not_claimed',
        assumptions=[('Native parser/future-if frontier and private byte projection correspondence' if condition else 'Native parser/simple-frontier and private byte projection correspondence' if statement else 'Native literal/frontier and byte projection correspondence')+'; unchanged prefix oracle/predicate meanings',
                     'Current declared contracts and all retained prefix/suffix VCs remain required'])
    # Save original evidence before the live interpreter appends its suffix.
    archive=output/('condition-edit-origin' if condition else 'statement-edit-origin' if statement else 'literal-edit-origin');archive.mkdir()
    for name in ('native-result.json','states.jsonl','execution.txt','stderr.log'):
        if (engine.origin/name).exists():shutil.copy2(engine.origin/name,archive/name)
    for name in ('input-snapshot.json','structure.json','result.json','request.json'):
        shutil.copy2(engine.capture_origin/name,archive/name)
    shutil.copytree(before['directory'],archive/'inputs-origin')
    if (engine.capture_origin/'updater').is_dir():
        shutil.copytree(engine.capture_origin/'updater',archive/'updater-origin')
    (archive/'transfer.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt

def message(selection,env,output,receipt):
    fields=[str(output/'updater'),env.get('QCP_UPDATER_CONFIG',''),env['QCP_INPUT_SNAPSHOT_DIR'],
        env['QCP_UPDATER_SOURCE_SHA256'],env['QCP_UPDATER_INPUT_SNAPSHOT_SHA256'],
        env.get('QCP_UPDATER_MEMO_CONTEXT',''),env.get('QCP_UPDATER_MEMO_CONTEXT_SHA256','')]
    if any('\n' in s or '\0' in s or len(s.encode())>7900 for s in fields):raise ValueError('Source-edit paths cannot be encoded')
    edits=receipt['edits']
    return (f"edit {receipt.get('protocol',4)} {selection['line']} {selection['column'] or 0} {selection['position']}\n"+
        '\n'.join(fields)+'\n'+str(len(edits))+'\n'+''.join(
            f"{e['line']} {e['column']} {e['offset']} {e['width']} {e['before']} {e['after']}\n" for e in edits)).encode()
