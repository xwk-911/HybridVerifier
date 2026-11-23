"""Contract-only backgrounds for read-only observations, never native resumes.

Actual callee implementations remain versioned proof debts. The selected caller,
all bytes outside native-owned bodies and all non-source inputs stay bound.
"""
import copy
import hashlib
import re
from hybrid_update_protocol import content_hash
from program_structure import ControlGraph
from source_body_dependencies import _body_span, _offset

POLICY='contract-context-transition.v1'
PLACEHOLDER=b'{ /* QCP_UNEXECUTED_CALLEE_BODY */ }'



def local_body_annotations(body):
    """Global Coq/strategy/logic commands are accepted inside C braces too.

    Only explicit local Inv/Assert annotations may disappear with a body. Skip
    ordinary strings/comments before looking for native annotation delimiters.
    The complete native prepass has already validated each annotation grammar.
    """
    i=0
    while i<len(body):
        if body[i] in (34,39):
            quote=body[i];i+=1
            while i<len(body) and body[i]!=quote:i+=2 if body[i]==92 else 1
            i+=1
        elif body.startswith(b'/*',i) or body.startswith(b'//',i):
            block=body.startswith(b'/*',i);annotation=body[i+2:i+3]==b'@'
            end=body.find(b'*/' if block else b'\n',i+2)
            if end<0:
                if block:raise ValueError('Unterminated native body comment')
                end=len(body)
            if annotation:
                content=body[i+3:end].lstrip()
                if re.match(rb'(?:Inv|Assert)\b',content) is None:
                    raise ValueError('Body annotation may change global logic/module/strategy context')
            i=end+(2 if block else 1)
        else:i+=1


def project(raw,structure,source,selected):
    if (not isinstance(structure,dict) or structure.get('schema')!='qcp.program-structure.v1'
            or structure.get('complete_translation_unit') is not True
            or structure.get('analysis_mode')!='syntax_only'
            or structure.get('proof_status')!='not_claimed'):
        raise ValueError('Complete syntax-only native structure required')
    if b'#' in raw or b'\\\n' in raw or b'\\\r\n' in raw or b'??' in raw:
        raise ValueError('Preprocessor/spliced body context requires native execution')
    normalized=copy.deepcopy(structure);bodies={};ranges=[];names=set()
    for function in normalized['functions']:
        graph=ControlGraph(function);name=function['name']
        if name in names:raise ValueError('Ambiguous native function inventory')
        names.add(name)
        if name==selected:continue
        node=graph.nodes[function['root']];start,end=node.get('start') or {},node.get('end') or {}
        if start.get('file')!=str(source) or end.get('file')!=str(source):continue
        # The braces are paired lexically within the native root range; strings
        # and comments do not make an earlier contract/global declaration a body.
        opening,close=_body_span(raw,_offset(raw,start),_offset(raw,end))
        body=raw[opening:close];local_body_annotations(body);ranges.append((opening,close))
        bodies[name]=dict(start=opening,end=close,sha256=hashlib.sha256(body).hexdigest(),
                          lines=body.count(b'\n'),bytes=len(body))
        # Preserve interfaces outside these braces in the actual source bytes.
        # Other metadata/foreign functions remain strict; implementation CFG and
        # node IDs are intentionally not caller-execution dependencies.
        function['nodes']=[];function['root']=None
        function['body_proof']='implementation_omitted_still_unproved'
    if selected not in names:raise ValueError('Selected caller absent')
    ranges.sort()
    if any(a[1]>b[0] for a,b in zip(ranges,ranges[1:])):raise ValueError('Overlapping native function bodies')
    masked=raw
    for a,b in reversed(ranges):
        # Keep physical line numbering for both native source-context renderers.
        masked=masked[:a]+PLACEHOLDER+b'\n'*raw[a:b].count(b'\n')+masked[b:]
    return dict(policy=POLICY,text=masked.decode('utf-8'),source_sha256=hashlib.sha256(masked).hexdigest(),
                structure_sha256=content_hash(normalized),bodies=bodies,ranges=[list(r) for r in ranges])
