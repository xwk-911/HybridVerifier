"""Read-only prefix observations after irrelevant isolated integer edits.
Recompute the full conservative CFG slice; never trust line ordering or a saved
slice. No AST, assertion, certificate or fresh name is imported/rebound.
"""
import copy,hashlib,re
from hybrid_update_protocol import content_hash
from program_structure import graph_for
from literal_edit_continuation import projection as literal_projection
import input_snapshot
from updater_memo import POLICY

SCHEMA='qcp.unexecuted-literal-result-reuse.v1'
REMAPPED=re.compile(rb'(?m)^[ \t]*#[ \t]*(?:line\b|[0-9])')

def physical_inputs(folder,inventory):
    for item in inventory['files']:
        with input_snapshot.regular_input(folder/item['snapshot']) as stream:
            raw=stream.read(item['bytes']+1)
        if len(raw)!=item['bytes'] or hashlib.sha256(raw).hexdigest()!=item['sha256']:
            raise ValueError('Captured prefix dependency bytes changed')
        if REMAPPED.search(raw):
            raise ValueError('Remapped native input cannot establish physical literal ranges')

def project(raw,structure,source,selected,selection):
    if b'\\\n' in raw or b'\\\r\n' in raw or b'??' in raw or REMAPPED.search(raw):
        raise ValueError('Physical main-source coordinates required')
    graph=graph_for(structure,selected)
    plan=graph.slice(source,selection['line'],selection['position'],selection['column'])
    if not plan['targets'] or plan['structurally_unreachable_targets']:
        raise ValueError('Reachable exact query operations required')
    required=set(plan['required_points'])
    full=literal_projection(raw,structure,source,selected)
    ranges={ident:r for ident,r in full['ranges'].items() if r['isolated'] and
            not any(p.startswith(str(ident)+':') for p in required)}
    normalized=copy.deepcopy(structure)
    changed=next(f for f in full['structure']['functions'] if f['name']==selected)
    byid={n['id']:n for n in changed['nodes']}
    for function in normalized['functions']:
        if function['name']==selected:
            function['nodes']=[copy.deepcopy(byid[n['id']]) if n['id'] in ranges else n for n in function['nodes']]
    masked=raw;bodies={}
    for ident,r in sorted(ranges.items(),key=lambda pair:pair[1]['offset'],reverse=True):
        start=r['offset'];end=start+r['width']
        masked=masked[:start]+b'QCP_UNEXECUTED_LITERAL'+masked[end:]
        bodies[str(ident)]=dict(start=start,end=end,value=r['before'],node=ident,line=r['line'],column=r['column'])
    return dict(source_sha256=hashlib.sha256(masked).hexdigest(),
        structure_sha256=content_hash(dict(structure=normalized,targets=plan['targets'],required_points=plan['required_points'])),
        bodies=bodies,targets=plan['targets'],required_points=plan['required_points'],
        control_coverage=plan['control_coverage'])
