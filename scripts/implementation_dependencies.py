"""Proof-only implementation versions, independent of abstract caller execution.

The registry schedules proof work. Neither a version nor a receipt validates a
contract. Files also read by native execution or an updater keep their ordinary
semantic invalidation, even if this registry lists them too.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import re

from hybrid_update_protocol import content_hash
from point_cache import version
import input_snapshot

SCHEMA='qcp.implementation-proof-dependencies.v1'


class ImplementationDependencies:
    def __init__(self,path=None):
        self.path=Path(path).absolute() if path is not None else None

    def guard_destinations(self,snapshot,output,cache=None):
        paths=([self.path] if self.path else [])+[
            Path(entry['requested']) for row in snapshot['functions'].values()
            for group in ('implementation','receipts') for entry in row[group]]
        for path in paths:
            if any(output==p or output in p.parents for p in (path.absolute(),path.resolve())):
                raise ValueError('Output tree must not contain implementation registry or proof inputs')
            if cache is not None and any(cache==p or cache in p.parents for p in (path.absolute(),path.resolve())):
                raise ValueError('Cache tree must not contain implementation registry or proof inputs')

    def snapshot(self):
        if self.path is None:
            return dict(schema=SCHEMA,registry=None,functions={})
        descriptor=version(self.path)
        with input_snapshot.regular_input(self.path) as stream:
            raw=stream.read(1024*1024+1)
        if len(raw)>1024*1024:raise ValueError('Implementation registry exceeds one MiB')
        import hashlib
        if hashlib.sha256(raw).hexdigest()!=descriptor['sha256']:
            raise ValueError('Implementation registry changed while reading')
        document=json.loads(raw)
        if (not isinstance(document,dict) or set(document)!={'schema','functions'}
                or document['schema']!=SCHEMA or not isinstance(document['functions'],dict)
                or len(document['functions'])>1024):
            raise ValueError('Invalid implementation proof dependency registry')
        functions={}
        for name,entry in document['functions'].items():
            if (not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*',name)
                    or not isinstance(entry,dict) or set(entry)!={'implementation','receipts'}):
                raise ValueError('Invalid implementation proof dependency entry')
            groups={}
            for kind in ('implementation','receipts'):
                paths=entry[kind]
                if (not isinstance(paths,list) or (kind=='implementation' and not paths)
                        or len(paths)>1024 or any(not isinstance(p,str) or not p or '\0' in p for p in paths)
                        or len(set(paths))!=len(paths)):
                    raise ValueError('Invalid implementation/receipt dependency paths')
                groups[kind]=[version(p,base=self.path.parent,optional=True) for p in paths]
            functions[name]=groups
        if version(self.path)!=descriptor:
            raise ValueError('Implementation registry changed while reading')
        return dict(schema=SCHEMA,registry=descriptor,functions=functions)


def relevant_names(result):
    return sorted({d['call']['callee'] for d in result.get('structural_dependencies',[])
        if d.get('kind')=='callee_body' and isinstance(d.get('call',{}).get('callee'),str)})


def reconcile(result,initial,current,previous=None):
    """Refresh debt while preserving states and every native obligation exactly."""
    origin=result.get('implementation_dependencies')
    if current['registry'] is None and origin is None:
        return result,None
    if previous is None:previous=origin
    before=(previous or {}).get('functions',{})
    names=relevant_names(result);rows={};invalidated=[];pending=[]
    for name in names:
        entry=current['functions'].get(name)
        old=before.get(name)
        earlier=initial['functions'].get(name)
        changed_during=entry!=earlier
        if entry is None:
            row=dict(status='implementation_not_provided',implementation=[],receipts=[],
                     implementation_sha256=None,receipt_sha256=None)
        else:
            present=all(p['sha256'] is not None for p in entry['implementation'])
            row=dict(status='not_checked' if present else 'implementation_missing',
                implementation=entry['implementation'],receipts=entry['receipts'],
                implementation_sha256=content_hash(entry['implementation']),
                receipt_sha256=content_hash(entry['receipts']))
        row.update(proof_valid=False,receipt_status='unvalidated',
                   contract_inputs_sha256=result.get('input_snapshot_sha256'),
                   changed_during_query=changed_during)
        rows[name]=row
        if old is None:reason='new_dependency'
        elif old.get('contract_inputs_sha256')!=row['contract_inputs_sha256']:reason='contract_context_changed'
        elif old.get('implementation_sha256')!=row['implementation_sha256']:reason='implementation_changed'
        elif old.get('receipt_sha256')!=row['receipt_sha256']:reason='receipt_changed'
        else:reason=None
        task=dict(callee=name,implementation_sha256=row['implementation_sha256'],
                  receipt_sha256=row['receipt_sha256'],status=row['status'],
                  contract_inputs_sha256=result.get('input_snapshot_sha256'),
                  required_action='check_current_implementation_against_declared_contract')
        pending.append(task)
        if reason is not None or changed_during:
            invalidated.append({**task,'reason':'changed_during_query' if changed_during else reason,
                'previous_implementation_sha256':old.get('implementation_sha256') if old else None})
    evidence=dict(schema=SCHEMA,registry=current['registry'],functions=rows,
        proof_status='not_claimed',all_contract_bodies_verified=False)
    refreshed=copy.deepcopy(result)
    refreshed['implementation_dependencies']=evidence
    refreshed['proof_refresh']=dict(schema='qcp.implementation-proof-refresh.v1',
        pending=pending,invalidated=invalidated,states_changed_by_refresh=False,
        native_vcs_changed_by_refresh=False,proof_status='not_claimed',
        origin_evidence_sha256=content_hash(origin) if origin else None)
    for dependency in refreshed.get('structural_dependencies',[]):
        if dependency.get('kind')=='callee_body':
            name=dependency.get('call',{}).get('callee')
            dependency['implementation_proof']=rows.get(name,dict(status='dynamic_target_unresolved',proof_valid=False))
            dependency['status']='not_checked'
    assert refreshed['states']==result['states'] and refreshed['dependencies']==result['dependencies']
    assert refreshed['proof_status']==result['proof_status']=='not_claimed'
    return refreshed,evidence


def refresh(result,registry,initial,cache=None,output=None):
    if registry.path is None and 'implementation_dependencies' not in result:return result
    current=registry.snapshot()
    if cache is None:
        updated,evidence=reconcile(result,initial,current)
        return updated
    # This tracks the latest observed proof versions, not proof validity. A
    # distinct registry has its own ledger even if its abstract point key matches.
    identity=content_hash(dict(point=cache.key,registry=str(registry.path)))
    folder=cache.root/'proof-contexts';path=folder/(identity+'.json')
    with cache.lock():
        previous=None
        if path.exists():
            try:
                with input_snapshot.regular_input(path) as stream:previous=json.load(stream)
                if (not isinstance(previous,dict) or previous.get('schema')!=SCHEMA
                        or previous.get('proof_status')!='not_claimed'
                        or not isinstance(previous.get('functions'),dict)
                        or any(not isinstance(row,dict) or row.get('proof_valid') is not False
                            for row in previous['functions'].values())):previous=None
            except (OSError,ValueError,AttributeError):previous=None
        updated,evidence=reconcile(result,initial,current,previous)
        if evidence is not None:
            # Proof-only edits may race; a new version is pending, never proved.
            if registry.snapshot()!=current:
                raise ValueError('Implementation proof dependencies changed during publication')
            folder.mkdir(exist_ok=True)
            import os,tempfile
            fd,name=tempfile.mkstemp(prefix='.proof-',dir=folder)
            try:
                with os.fdopen(fd,'w') as stream:json.dump(evidence,stream,ensure_ascii=False,indent=2)
                Path(name).replace(path)
            finally:Path(name).unlink(missing_ok=True)
    return updated


def unavailable(result,registry,error):
    updated=copy.deepcopy(result)
    updated['implementation_dependencies']=dict(schema=SCHEMA,
        registry=str(registry.path) if registry.path else None,functions={},
        status='snapshot_unavailable',proof_status='not_claimed',all_contract_bodies_verified=False)
    updated['proof_refresh']=dict(schema='qcp.implementation-proof-refresh.v1',
        status='snapshot_unavailable',error=str(error),proof_status='not_claimed',
        pending=[dict(callee=name,status='not_checked',required_action='resolve_implementation_dependencies')
                 for name in relevant_names(result)],invalidated=[],states_changed_by_refresh=False,
        native_vcs_changed_by_refresh=False)
    for item in updated.get('structural_dependencies',[]):
        if item.get('kind')=='callee_body':
            item['status']='not_checked'
            item['implementation_proof']=dict(status='snapshot_unavailable',proof_valid=False)
    return updated
