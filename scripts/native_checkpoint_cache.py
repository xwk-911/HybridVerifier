"""Bounded immutable native checkpoints and history-bound fragment results.

Forking an entry leaves it unchanged. Each edge computes a new exit checkpoint
and observation; replay checks the observation's bytes and its full semantic
context. JSON is never converted back into a native assertion or interpreter.
Linux double-fork workers are adopted by this controller, a temporary subreaper.
"""
from __future__ import annotations

import copy
import json
import shutil
import ctypes
import hashlib
import os
from pathlib import Path
import select
import signal
import socket
import struct
import subprocess
import time
import uuid

from hybrid_update_protocol import content_hash
from native_continuation import NativeContinuation, semantic_context
import input_snapshot

ARTIFACTS=('native-result.json','states.jsonl','execution.txt','stderr.log')


class CheckpointArtifactError(ValueError):
    pass


class AdoptedProcess:
    """Only waits on the adopted child whose pidfd was opened before its ACK."""
    def __init__(self,pid):
        self.pid=pid;self.returncode=None;self.fd=os.pidfd_open(pid)

    def poll(self):
        if self.returncode is None:
            pid,status=os.waitpid(self.pid,os.WNOHANG)
            if pid:self.returncode=os.waitstatus_to_exitcode(status)
        return self.returncode

    def wait(self,timeout=None):
        until=time.monotonic()+timeout if timeout is not None else None
        poll=select.poll();poll.register(self.fd,select.POLLIN)
        while self.poll() is None:
            remaining=until-time.monotonic() if until is not None else 3600
            if remaining<=0:raise subprocess.TimeoutExpired('native checkpoint',timeout)
            poll.poll(max(1,int(remaining*1000)))
        return self.returncode

    def close(self):
        if self.fd is not None:os.close(self.fd);self.fd=None


class NativeCheckpointCache:
    def __init__(self,max_size=4):
        if type(max_size) is not int or not 2<=max_size<=32:
            raise ValueError('Checkpoint cache size must be between 2 and 32')
        self.max_size=max_size;self.nodes=[];self.owners=set();self.context=None
        self.receipt=None;self.id=uuid.uuid4().hex;self.previous_subreaper=None
        self.stats=dict(fragment_result_hits=0,entry_clones=0,cold_queries=0,
                        observation_hits=0,evictions=0,peak_checkpoints=0,rejected_artifacts=0,
                        edited_entry_clones=0,rejected_source_edits=0)
        self.busy=False
        self.current=None;self.requested_entry=None

    def select_entry(self,checkpoint):
        """A cache hint referring to a previous query's immutable checkpoint."""
        self.requested_entry=checkpoint

    def __enter__(self):
        libc=ctypes.CDLL(None,use_errno=True);value=ctypes.c_int()
        if libc.prctl(37,ctypes.byref(value),0,0,0):
            raise OSError(ctypes.get_errno(),'Cannot read child-subreaper setting')
        if libc.prctl(36,1,0,0,0):
            raise OSError(ctypes.get_errno(),'Cannot adopt checkpoint workers')
        self.previous_subreaper=value.value
        return self

    def __exit__(self,*args):
        try:self.close()
        finally:
            if self.previous_subreaper is not None:
                libc=ctypes.CDLL(None,use_errno=True)
                if libc.prctl(36,self.previous_subreaper,0,0,0):
                    raise OSError(ctypes.get_errno(),'Cannot restore child-subreaper setting')
                self.previous_subreaper=None

    @staticmethod
    def _retire(node):
        engine=node['engine'];process=engine.process
        if engine.socket:
            try:engine.socket.sendall(b'close\n')
            except OSError:pass
            engine.socket.close();engine.socket=None
        if process:
            try:
                process.wait(timeout=.2)
            except subprocess.TimeoutExpired:
                fd=os.pidfd_open(process.pid)
                try:signal.pidfd_send_signal(fd,signal.SIGKILL)
                except ProcessLookupError:pass
                finally:os.close(fd)
                process.wait(timeout=2)
            finally:
                if isinstance(process,AdoptedProcess):process.close()
            engine.process=None

    def close(self):
        # Native failure can leave adapters in other process groups. Keep the
        # original owner tags even after eviction of their root checkpoints.
        try:
            checkpoints={n['engine'].process.pid for n in self.nodes
                         if n['engine'].process and n['engine'].process.poll() is None}
            adopted=set()
            for token in self.owners:
                owner=NativeContinuation();owner.owner_token=token;owner.close()
                adopted.update(owner.owned_process_ids)
            for node in self.nodes:self._retire(node)
            for pid in adopted-checkpoints:
                try:os.waitpid(pid,os.WNOHANG)
                except ChildProcessError:pass
        finally:
            self.nodes=[];self.owners=set();self.context=None;self.current=None

    @staticmethod
    def _versions(engine):
        files={}
        for name in ARTIFACTS:
            path=engine.origin/name
            if not path.exists():continue
            with input_snapshot.regular_input(path) as stream:
                size=os.fstat(stream.fileno()).st_size;raw=stream.read(size+1)
            if len(raw)!=size:raise ValueError('Checkpoint artifact changed while recording')
            files[name]=dict(sha256=hashlib.sha256(raw).hexdigest(),bytes=size)
        if not {'native-result.json','states.jsonl'}<=files.keys():
            raise ValueError('Checkpoint observation is incomplete')
        return files

    @staticmethod
    def _copy(node,output,prefix=False):
        # Hash the bytes actually copied. A replaced or corrupted journal must
        # not fabricate an arrival when it becomes another child's prefix.
        try:
            for name,expected in node['files'].items():
                if prefix and name=='native-result.json':continue
                with input_snapshot.regular_input(node['engine'].origin/name) as stream:
                    raw=stream.read(expected['bytes']+1)
                if len(raw)!=expected['bytes'] or hashlib.sha256(raw).hexdigest()!=expected['sha256']:
                    raise ValueError('Checkpoint observation artifact changed: '+name)
                (output/name).write_bytes(raw)
        except (OSError,ValueError) as exc:raise CheckpointArtifactError(str(exc)) from exc

    def _add(self,engine,selection,parent=None):
        try:files=self._versions(engine)
        except BaseException:self._retire(dict(engine=engine));raise
        node=dict(id=uuid.uuid4().hex,engine=engine,selection=dict(selection),
            files=files,context=engine.context or self.context,parent=parent['id'] if parent else None,
            history=content_hash(dict(entry=parent['history'] if parent else None,
                target=selection,observation=files,context=engine.context or self.context)))
        self.nodes.append(node)
        self.current=node['id']
        if len(self.nodes)>self.max_size:
            self._retire(self.nodes.pop(0));self.stats['evictions']+=1
        self.stats['peak_checkpoints']=max(self.stats['peak_checkpoints'],len(self.nodes))
        return node

    def _receipt(self,node,kind,executed):
        engine=node['engine'];live=bool(engine.process and engine.process.poll() is None)
        receipt=dict(schema='qcp.native-checkpoint-cache.v1',status='cold' if kind=='cold' else 'resumed',
            reuse=kind,session=self.id,checkpoint=node['id'],entry_checkpoint=node['parent'],
            history_sha256=node['history'],live=live,native_executed=executed,
            requested_entry=self.requested_entry,
            generation=engine.generation,native_pid=engine.process.pid if engine.process else None,
            origin_output=str(engine.origin),proof_status='not_claimed',
            stored_checkpoints=len(self.nodes),max_checkpoints=self.max_size,
            source_sha256=node['context'][0]['source']['sha256'],input_snapshot_sha256=node['context'][1])
        if engine.source_edit_history:receipt['source_edit_reuse']=copy.deepcopy(engine.source_edit_history)
        return receipt

    def _edit_plan(self,node,output,env,context):
        if env.get('QCP_NATIVE_CONDITION_EDITS')=='1':
            import condition_edit_continuation as edits
        else:
            import statement_edit_continuation as edits
        import literal_edit_continuation as common
        directory=output/'checkpoint-edit-attempts'/node['id'];directory.mkdir(parents=True)
        capture=common.capture(output)
        with input_snapshot.regular_input(output/'input-snapshot.json') as stream:metadata=json.load(stream)
        metadata['directory']=str(capture['directory'].resolve())
        (directory/'input-snapshot.json').write_text(json.dumps(metadata))
        with input_snapshot.regular_input(output/'structure.json') as stream:
            (directory/'structure.json').write_bytes(stream.read())
        receipt=edits.plan(node['engine'],context,env,directory)
        return receipt,directory

    def _fork(self,parent,output,env,selection,deadline,edit_receipt=None):
        self._copy(parent,output,prefix=True)
        records=str(output/'updater');config=env.get('QCP_UPDATER_CONFIG','')
        values=(records,config,str(output))
        if any('\n' in p or '\0' in p or len(os.fsencode(p))>7900 for p in values):
            raise ValueError('Checkpoint output path cannot be encoded')
        listener=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM)
        endpoint='qcp-checkpoint-'+uuid.uuid4().hex
        listener.bind('\0'+endpoint);listener.listen(1)
        source=parent['engine'];child=None
        try:
            message=(f"fork 3 {selection['line']} {selection['column'] or 0} {selection['position']}\n"
                     f"{records}\n{config}\n{output}\n{endpoint}\n").encode()
            if edit_receipt is not None:
                if edit_receipt['protocol']==8:
                    import condition_edit_continuation as edits
                else:
                    import statement_edit_continuation as edits
                lines=edits.message(selection,env,output,edit_receipt).split(b'\n')
                message=((lines[0].replace(b'edit 8 ',b'forkedit 9 ',1) if edit_receipt['protocol']==8 else lines[0].replace(b'edit 6 ',b'forkedit 7 ',1))+b'\n'+
                    b'\n'.join(lines[1:3])+b'\n'+os.fsencode(output)+b'\n'+endpoint.encode()+b'\n'+
                    b'\n'.join(lines[3:]))
            source.socket.settimeout(max(.001,deadline-time.monotonic()))
            source.socket.sendall(message)
            acknowledgement=source._line(deadline)
            if acknowledgement=='cannot_resume' and edit_receipt is not None:return None
            if acknowledgement!='forked 3':raise ValueError('Invalid checkpoint fork acknowledgement')
            listener.settimeout(max(.001,deadline-time.monotonic()))
            connected,_=listener.accept()
            child=NativeContinuation();child.socket=connected;child.origin=output
            child.context=self.context;child.generation=source.generation
            pid,uid,_=struct.unpack('3i',connected.getsockopt(socket.SOL_SOCKET,socket.SO_PEERCRED,12))
            if uid!=os.getuid():raise ValueError('Checkpoint peer has a different owner')
            tag=('QCP_NATIVE_CONTINUATION_TOKEN='+source.owner_token).encode()
            process=Path('/proc')/str(pid)
            if (tag not in (process/'environ').read_bytes().split(b'\0') or
                    int((process/'stat').read_text().rsplit(')',1)[1].split()[1])!=os.getpid()):
                raise ValueError('Checkpoint peer is not an owned adopted worker')
            child.process=AdoptedProcess(pid)
            child.owner_token=source.owner_token
            connected.settimeout(max(.001,deadline-time.monotonic()))
            connected.sendall(b'attached 3\n')
            ack=child._line(deadline)
            if ack=='cannot_resume':
                self._retire(dict(engine=child));return None
            if ack!=('resuming 9' if edit_receipt and edit_receipt['protocol']==8 else 'resuming 7' if edit_receipt is not None else 'resuming 2'):
                raise ValueError('Invalid forked continuation acknowledgement')
            child.source_edit_history=copy.deepcopy(source.source_edit_history)
            if edit_receipt is not None:
                edit_receipt['transfer_status']='native_accepted'
                child.source_edit_history.append(edit_receipt)
            answer=child._line(deadline)
            if answer is None:
                code=child.process.wait(timeout=max(.001,deadline-time.monotonic()))
                self._retire(dict(engine=child))
            elif answer.startswith('snapshot 2 ') and len(answer.split())==3:
                code=int(answer.split()[2]);child.generation+=1
                if code:self._retire(dict(engine=child))
            else:raise ValueError('Invalid forked snapshot response')
            if not code:
                with input_snapshot.regular_input(output/'structure.json') as stream:
                    child.capture_structure_sha256=hashlib.sha256(stream.read()).hexdigest()
                child.capture_origin=output
                with input_snapshot.regular_input(output/'native-result.json') as stream:native=json.load(stream)
                summary=native.get('program_point_query',{})
                child.source_edit_protocol=summary.get('source_edit_protocol',0)
                child.statement_edit_protocol=summary.get('statement_edit_protocol',0)
                child.checkpoint_edit_protocol=summary.get('checkpoint_edit_protocol',0)
                child.condition_edit_protocol=summary.get('condition_edit_protocol',0)
                if (summary.get('source_edit_generation',0)!=len(child.source_edit_history) or
                    summary.get('source_edit_count',0)!=sum(len(r['edits']) for r in child.source_edit_history) or
                    summary.get('source_sha256')!=self.context[0]['source']['sha256'] or
                    summary.get('input_snapshot_sha256')!=self.context[1]):
                    raise ValueError('Forked edited-source receipt mismatches actual native execution')
            return child,code
        except BaseException:
            if child is not None:
                # Whole-session cancellation below owns any adapter descendants.
                if child.socket:child.socket.close();child.socket=None
                if child.process:
                    self.nodes.append(dict(engine=child))
            raise
        finally:listener.close()

    def invoke(self,command,cwd,env,output,timeout,binding,snapshot,selection):
        if self.busy:raise ValueError('Concurrent checkpoint-cache requests are unsupported')
        if self.previous_subreaper is None:raise ValueError('Use the checkpoint cache as a context manager')
        self.busy=True;self.receipt=None;deadline=time.monotonic()+timeout
        try:
            context=semantic_context(binding,snapshot)
            condition_enabled=env.get('QCP_NATIVE_CONDITION_EDITS')=='1'
            edit_enabled=condition_enabled or env.get('QCP_NATIVE_STATEMENT_EDITS')=='1'
            if self.context is not None and self.context!=context and not edit_enabled:self.close()
            self.context=context
            hint=self.requested_entry
            preferred=hint if hint is not None else self.current
            def replay(node,kind):
                try:self._copy(node,output)
                except (OSError,ValueError):
                    self._retire(node);self.nodes.remove(node);self.stats['rejected_artifacts']+=1;return False
                if time.monotonic()>=deadline:raise TimeoutError('Checkpoint replay deadline')
                self.nodes.remove(node);self.nodes.append(node)
                self.current=node['id'];self.receipt=self._receipt(node,kind,False)
                self.stats['fragment_result_hits' if kind=='fragment_result' else 'observation_hits']+=1
                return True
            for node in list(reversed(self.nodes)):
                if node['context']!=context or node['selection']!=selection:continue
                if node['id']==preferred:
                    if replay(node,'checkpoint_observation'):return 0,False
                elif preferred is not None and node['parent']==preferred:
                    if replay(node,'fragment_result'):return 0,False
            candidates=list(reversed(self.nodes))
            candidates.sort(key=lambda node:node['id']!=preferred)
            if hint is not None:candidates=[node for node in candidates if node['id']==hint]
            for node in candidates:
                engine=node['engine']
                if not engine.process or engine.process.poll() is not None:continue
                for observed in list(reversed(self.nodes)):
                    if observed['context']==context and observed['parent']==node['id'] and observed['selection']==selection:
                        if replay(observed,'fragment_result'):return 0,False
                edit_receipt=None;attempt=None
                if node['context']!=context:
                    if not edit_enabled or (engine.condition_edit_protocol!=9 if condition_enabled else engine.checkpoint_edit_protocol!=7):continue
                    try:edit_receipt,attempt=self._edit_plan(node,output,env,context)
                    except (OSError,ValueError,KeyError,StopIteration) as exc:
                        directory=output/'checkpoint-edit-attempts'/node['id']
                        if directory.is_dir():
                            (directory/'rejection.json').write_text(json.dumps(dict(stage='planning',reason=str(exc),entry=node['id'])))
                        self.stats['rejected_source_edits']+=1;continue
                try:cloned=self._fork(node,output,env,selection,deadline,edit_receipt)
                except CheckpointArtifactError:
                    self._retire(node);self.nodes.remove(node);self.stats['rejected_artifacts']+=1;continue
                if cloned is None:
                    if edit_receipt is not None:
                        (attempt/'rejection.json').write_text(json.dumps(dict(stage='native',reason='frontier/parser/target guard rejected',entry=node['id'])))
                        self.stats['rejected_source_edits']+=1
                    continue
                child,code=cloned
                if code:
                    self.receipt=dict(schema='qcp.native-checkpoint-cache.v1',status='execution_error',live=False,
                                      engine_returncode=code,proof_status='not_claimed')
                    self.close();return code,False
                if edit_receipt is not None:
                    archive='condition-edit-origin' if edit_receipt['protocol']==8 else 'statement-edit-origin'
                    shutil.move(str(attempt/archive),str(output/archive))
                    self.stats['edited_entry_clones']+=1
                self.nodes.remove(node);self.nodes.append(node)
                saved=self._add(child,selection,node)
                if time.monotonic()>=deadline:raise TimeoutError('Checkpoint publication deadline')
                self.stats['entry_clones']+=1;self.receipt=self._receipt(saved,('edited_checkpoint_observation' if node['selection']==selection else 'edited_checkpoint_entry') if edit_receipt else 'checkpoint_entry',True)
                return code,False
            root=NativeContinuation()
            if time.monotonic()>=deadline:raise TimeoutError('Checkpoint query deadline')
            code,timed_out=root.invoke(command,cwd,{**env,'QCP_NATIVE_CHECKPOINT_FORKS':'1'},output,
                max(.001,deadline-time.monotonic()),binding,snapshot,selection)
            self.stats['cold_queries']+=1
            if root.owner_token:self.owners.add(root.owner_token)
            if code or timed_out:
                self.receipt=dict(root.receipt or {});self.close();return code,timed_out
            saved=self._add(root,selection);self.receipt=self._receipt(saved,'cold',True)
            return code,False
        except (TimeoutError,socket.timeout,subprocess.TimeoutExpired):
            self.close();self.receipt=dict(schema='qcp.native-checkpoint-cache.v1',status='timeout',live=False,
                                          proof_status='not_claimed')
            return 124,True
        except (OSError,ValueError) as exc:
            self.close();self.receipt=dict(schema='qcp.native-checkpoint-cache.v1',status='execution_error',live=False,
                                          error=str(exc),proof_status='not_claimed')
            return 2,False
        except BaseException:self.close();raise
        finally:self.busy=False;self.requested_entry=None
