"""Checked future if-header edits from immutable live cuts; no state import."""
import copy
import re
from program_structure import ControlGraph
from updater_memo import physical_lines
import literal_edit_continuation as common
import statement_edit_continuation as statements

POLICY='static-context-condition-transition.v1'


def projection(raw,structure,source,selected):
    if (structure.get('schema')!='qcp.program-structure.v1' or
            structure.get('complete_translation_unit') is not True or structure.get('analysis_mode')!='syntax_only'):
        raise ValueError('Complete current native structure required')
    if (b'\\\n' in raw or b'\\\r\n' in raw or b'??' in raw or
            re.search(rb'(?m)^[ \t]*#[ \t]*(?:line\b|[0-9])',raw)):
        raise ValueError('Physical if-header coordinates required; line remapping/splicing is unsupported')
    lines=physical_lines(raw);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    normalized=copy.deepcopy(structure);ranges={};found=0
    for function in normalized['functions']:
        ControlGraph(function)
        if function['name']!=selected:continue
        found+=1
        for node in function['nodes']:
            statement=node.get('statement')
            if node['kind']!='if' or not statement:continue
            start,end=statement.get('start'),statement.get('end')
            if not start or not end or start.get('file')!=str(source) or end.get('file')!=str(source):continue
            line,column,last=start.get('line'),start.get('column'),end.get('column')
            if (type(line)!=int or not 1<=line<=len(lines) or end.get('line')!=line or
                    type(column)!=int or type(last)!=int or not 0<=column<last<=len(lines[line-1]) or
                    node.get('start')!=start):continue
            text=lines[line-1]
            # A scope-opening brace may follow the header on this line. It
            # stays OUTSIDE the replaced range and in the exact byte/CFG
            # comparison. Any body token, comment or other suffix still
            # prevents projection; actual operation coordinates stay strict.
            suffix=text[last:].strip(b' \t\r\n')
            if text[:column].strip(b' \t\r\n') or suffix not in (b'',b'{'):continue
            a,b=offsets[line-1]+column,offsets[line-1]+last
            if b-a>8192 or b'\n' in raw[a:b] or b'\0' in raw[a:b]:continue
            if node['id'] in ranges:raise ValueError('Ambiguous if-header node')
            ranges[node['id']]=dict(offset=a,width=b-a,before=raw[a:b].decode(),line=line,column=column,isolated=True)
            # Native virtual branch-scope nodes inherit the header's terminal
            # location even when the physical brace is on the following line.
            # Normalize only non-operation scope anchors at that exact location;
            # all real statements/declarations/control locations remain strict.
            terminal=dict(end)
            for anchor in function['nodes']:
                if anchor['kind'] not in ('virtual','block_begin','block_end') or anchor.get('statement') is not None:continue
                for key in ('start','end'):
                    loc=anchor.get(key)
                    if (loc and loc.get('file')==terminal['file'] and loc.get('line')==terminal['line']
                            and loc.get('column') in (terminal['column']-1,terminal['column'])):
                        loc['column']=column
            statement['text']='QCP_FUTURE_IF;\n';statement['calls']=[];statement['end']['column']=column
    if found!=1:raise ValueError('Ambiguous selected function')
    ordered=sorted((r['offset'],r['offset']+r['width']) for r in ranges.values())
    if any(a[1]>b[0] for a,b in zip(ordered,ordered[1:])):raise ValueError('Overlapping header ranges')
    masked=raw
    for a,b in reversed(ordered):masked=masked[:a]+b'QCP_FUTURE_IF;'+masked[b:]
    return dict(bytes=masked,structure=normalized,ranges=ranges)


def plan(engine,context,env,output):return common.plan(engine,context,env,output,condition=True)

def message(selection,env,output,receipt):
    return statements.message(selection,env,output,receipt).replace(b'edit 6 ',b'edit 8 ',1)
