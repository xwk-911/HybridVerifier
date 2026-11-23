"""Checked current-parser simple-statement replacement, never symbolic-state import."""
import copy
from updater_memo import physical_lines, protected_statement_ranges
from program_structure import ControlGraph
import literal_edit_continuation as common


def projection(raw,structure,source,selected):
    if (structure.get('schema')!='qcp.program-structure.v1' or
            not structure.get('complete_translation_unit') or structure.get('analysis_mode')!='syntax_only'):
        raise ValueError('Complete current native structure required')
    lines=physical_lines(raw);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    normalized=copy.deepcopy(structure);ranges={};found=0
    for function in normalized['functions']:
        ControlGraph(function)
        if function['name']!=selected:continue
        found+=1
        protected=protected_statement_ranges(function,source,lines,offsets)
        for node in function['nodes']:
            statement=node.get('statement')
            if node['kind']!='normal' or not statement or statement.get('kind')!=0:continue
            start,end=statement.get('start'),statement.get('end')
            if not start or not end or start.get('file')!=str(source) or end.get('file')!=str(source):continue
            line,column=start.get('line'),start.get('column');last=end.get('column')
            if (type(line)!=int or not 1<=line<=len(lines) or end.get('line')!=line or
                    type(column)!=int or type(last)!=int or not 0<=column<last<=len(lines[line-1]) or
                    node.get('start')!=start or node.get('end')!=end):continue
            text=lines[line-1]
            if text[:column].strip(b' \t\r\n') or text[last:].strip(b' \t\r\n'):continue
            a,b=offsets[line-1]+column,offsets[line-1]+last
            if (b-a>8192 or b'\n' in raw[a:b] or b'\0' in raw[a:b] or
                    any(a<d and c<b for c,d in protected)):continue
            key=node['id']
            if key in ranges:raise ValueError('Ambiguous simple statement node')
            ranges[key]=dict(offset=a,width=b-a,before=raw[a:b].decode('utf-8'),line=line,column=column,isolated=True)
            statement['text']='QCP_FUTURE_SIMPLE;\n';statement['calls']=[]
            statement['end']['column']=column;node['end']['column']=column
    if found!=1:raise ValueError('Ambiguous selected function')
    ordered=sorted((e['offset'],e['offset']+e['width']) for e in ranges.values())
    if any(a[1]>b[0] for a,b in zip(ordered,ordered[1:])):raise ValueError('Overlapping simple source ranges')
    masked=raw
    for a,b in reversed(ordered):masked=masked[:a]+b'QCP_FUTURE_SIMPLE;'+masked[b:]
    return dict(bytes=masked,structure=normalized,ranges=ranges)


def plan(engine,context,env,output):return common.plan(engine,context,env,output,statement=True)


def message(selection,env,output,receipt):
    fields=[str(output/'updater'),env.get('QCP_UPDATER_CONFIG',''),env['QCP_INPUT_SNAPSHOT_DIR'],
        env['QCP_UPDATER_SOURCE_SHA256'],env['QCP_UPDATER_INPUT_SNAPSHOT_SHA256'],
        env.get('QCP_UPDATER_MEMO_CONTEXT',''),env.get('QCP_UPDATER_MEMO_CONTEXT_SHA256','')]
    if any('\n' in value or '\0' in value or len(value.encode())>7900 for value in fields):
        raise ValueError('Statement-edit paths cannot be encoded')
    edits=receipt['edits']
    return (f"edit 6 {selection['line']} {selection['column'] or 0} {selection['position']}\n"+
        '\n'.join(fields)+'\n'+str(len(edits))+'\n'+''.join(
            f"{e['line']} {e['column']} {e['offset']} {e['width']} {e['new_width']}\n" for e in edits)).encode()
