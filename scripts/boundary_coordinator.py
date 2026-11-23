"""Batch a ready semantic frontier across the existing owned native workers.

Workers retain C/solver state. Only their immutable updater payloads cross this
channel. Collect before acquiring the shared adapter permit, otherwise a single
permit could deadlock workers waiting to join the same boundary batch.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shlex
import socket
import struct
import subprocess
import sys
import threading
import time
import uuid

from hybrid_boundary_protocol import boundary_request, native_boundary_request, validate_boundary_patch

MAX_MESSAGE = 64 * 1024 * 1024


def receive(channel):
    def exact(count):
        chunks=[]
        while count:
            part=channel.recv(min(count,65536))
            if not part:raise EOFError('Boundary coordinator disconnected')
            chunks.append(part);count-=len(part)
        return b''.join(chunks)
    size=struct.unpack('!I',exact(4))[0]
    if size>MAX_MESSAGE:raise ValueError('Boundary message exceeds the resource limit')
    return json.loads(exact(size))


def send(channel,value):
    data=json.dumps(value,ensure_ascii=False,separators=(',',':')).encode()
    if len(data)>MAX_MESSAGE:raise ValueError('Boundary message exceeds the resource limit')
    channel.sendall(struct.pack('!I',len(data))+data)


def descendant(pid,ancestor):
    seen=set()
    while pid>1 and pid not in seen:
        if pid==ancestor:return True
        seen.add(pid)
        try:pid=int((Path('/proc')/str(pid)/'stat').read_text().rsplit(')',1)[1].split()[1])
        except (OSError,ValueError,IndexError):return False
    return False


class BoundaryCoordinator:
    def __init__(self,owner,cwd,env,output):
        self.owner=owner;self.cwd=cwd;self.env=dict(env)
        self.output=Path(output)/'boundary-coordination'/('execution-'+owner.owner)
        self.output.mkdir(parents=True,exist_ok=False)
        self.endpoint='qcp-boundary-'+uuid.uuid4().hex
        self.listener=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM)
        self.listener.bind('\0'+self.endpoint);self.listener.listen(64);self.listener.settimeout(.05)
        self.condition=threading.Condition();self.pending={};self.channels=set();self.handlers=[]
        self.stopped=False;self.batches=[];self.peers=0
        jobs=max(1,int(env.get('QCP_UPDATER_PATH_JOBS','1')))
        self.pool=ThreadPoolExecutor(max_workers=jobs,thread_name_prefix='boundary-batch')
        self.accept_thread=threading.Thread(target=self._accept,daemon=True)
        self.schedule_thread=threading.Thread(target=self._schedule,daemon=True)
        self.accept_thread.start();self.schedule_thread.start()

    def environment(self):
        return {'QCP_BOUNDARY_COORDINATOR':self.endpoint,
                'QCP_BOUNDARY_OWNER':self.owner.owner,
                'QCP_HYBRID_NL_UPDATE_CMD':shlex.join([sys.executable,str(Path(__file__).resolve())])}

    def _accept(self):
        while not self.stopped:
            try:channel,_=self.listener.accept()
            except socket.timeout:continue
            except OSError:return
            with self.condition:self.channels.add(channel)
            thread=threading.Thread(target=self._handle,args=(channel,),daemon=True)
            self.handlers.append(thread);thread.start()

    def _handle(self,channel):
        item=None
        try:
            channel.settimeout(max(.01,self.owner.deadline-time.monotonic())
                               if self.owner.deadline!=float('inf') else None)
            pid,uid,_=struct.unpack('3i',channel.getsockopt(socket.SOL_SOCKET,socket.SO_PEERCRED,12))
            value=receive(channel)
            if (not isinstance(value,dict) or set(value)!={'owner','task_id','description'}
                    or value['owner']!=self.owner.owner or uid!=os.getuid()):
                raise ValueError('Unowned boundary client')
            ident=value['task_id']
            if not isinstance(ident,str):raise ValueError('Invalid boundary task identity')
            deadline=min(self.owner.deadline,time.monotonic()+3)
            task=None
            while task is None and time.monotonic()<deadline and not self.owner.stopping.is_set():
                with self.owner.lock:task=self.owner.tasks.get(ident)
                if task is None:time.sleep(.005)
            if task is None or not descendant(pid,task['pid']):raise ValueError('Boundary client is not a task descendant')
            request=native_boundary_request({'QCP_HYBRID_NL_BOUNDARY':json.dumps(value['description'])})
            item={'task':ident,'request':request,'event':threading.Event(),'running':False,
                  'arrived_monotonic':time.monotonic()}
            with self.condition:
                if self.stopped or self.owner.stopping.is_set():raise InterruptedError('Boundary execution stopped')
                if ident in self.pending:raise ValueError('Native task submitted overlapping boundaries')
                self.pending[ident]=item;self.peers+=1;self.condition.notify_all()
            while not item['event'].wait(.05):
                if self.owner.stopping.is_set() or time.monotonic()>=self.owner.deadline:
                    raise InterruptedError('Boundary execution stopped')
            with self.condition:
                if self.pending.get(ident) is item:self.pending.pop(ident)
                self.condition.notify_all()
            send(channel,item['response'])
        except (OSError,ValueError,KeyError,EOFError,InterruptedError) as exc:
            try:send(channel,{'returncode':125,'stderr':str(exc),'patch':None})
            except OSError:pass
        finally:
            with self.condition:
                if item and self.pending.get(item['task']) is item:self.pending.pop(item['task'])
                self.channels.discard(channel);self.condition.notify_all()
            channel.close()

    def _schedule(self):
        while True:
            with self.condition:
                if self.stopped:return
                with self.owner.lock:tasks=list(self.owner.tasks.values())
                # No timeout-based guessing: a frontier is ready only when every
                # live native worker is waiting here or has drained its C work.
                ready=(tasks and not any(item['running'] for item in self.pending.values())
                       and all(t['done'] or t.get('draining') or t['id'] in self.pending for t in tasks))
                groups={}
                if ready:
                    for ident,item in sorted(self.pending.items()):
                        if item['running']:continue
                        payload=item['request']['payload'];first=payload['paths'][0]['payload']
                        key=(json.dumps(payload['boundary'],sort_keys=True),first['analysis_id'],
                             first['source_sha256'],first['engine_sha256'],first.get('input_snapshot_sha256',''))
                        groups.setdefault(key,[]).append(item)
                    for group in groups.values():
                        for item in group:item['running']=True
                for group in groups.values():self.pool.submit(self._dispatch,group)
                self.condition.wait(.01)

    def _dispatch(self,items):
        proc=None;started=time.monotonic();code=125;error='Boundary batch did not complete'
        with self.condition:
            number=len(self.batches)+1
            row={'index':number,'tasks':[i['task'] for i in items],
                 'boundary':items[0]['request']['payload']['boundary'],
                 'started_monotonic':started,'status':'running'}
            row['arrival_wait_seconds']={i['task']:started-i['arrived_monotonic'] for i in items}
            self.batches.append(row)
        directory=self.output/f'batch-{number:04d}'
        try:
            directory.mkdir()
            paths=[p for item in items for p in item['request']['payload']['paths']]
            combined=boundary_request(row['boundary'],paths)
            row['paths']=len(paths)
            description={'boundary':row['boundary'],'paths':[p['payload'] for p in paths]}
            input_file=directory/'native-input.json';input_file.write_text(json.dumps(description,ensure_ascii=False))
            input_file.chmod(0o400)
            env={**self.env,'QCP_HYBRID_NL_BOUNDARY_FILE':str(input_file),
                 'QCP_NATIVE_CONTINUATION_TOKEN':self.owner.owner}
            for key in ['QCP_HYBRID_NL_BOUNDARY','QCP_BOUNDARY_COORDINATOR','QCP_BOUNDARY_OWNER']:
                env.pop(key,None)
            command=['/bin/sh','-c',self.env['QCP_HYBRID_NL_UPDATE_CMD']]
            if self.owner.stopping.is_set():raise InterruptedError('Boundary execution stopped')
            proc=subprocess.Popen(command,cwd=self.cwd,env=env,stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
            while True:
                try:out,err=proc.communicate(timeout=.05);break
                except subprocess.TimeoutExpired:
                    if self.owner.stopping.is_set() or time.monotonic()>=self.owner.deadline:
                        raise InterruptedError('Boundary execution stopped')
            (directory/'stdout.json').write_bytes(out);(directory/'stderr.log').write_bytes(err)
            if proc.returncode:raise ValueError('Boundary adapter failed: '+err.decode(errors='replace')[-3000:])
            patch=validate_boundary_patch(combined,json.loads(out))
            replies={r['path_id']:r for r in patch['paths']}
            responses=[]
            # Validate the complete provider reply and every local slice before
            # releasing ANY of the waiting native workers.
            for item in items:
                local={'paths':[replies[p['payload']['path_id']] for p in item['request']['payload']['paths']]}
                responses.append({'returncode':0,'stderr':'','patch':validate_boundary_patch(item['request'],local)})
            for item,response in zip(items,responses):item['response']=response
            code=0;row['status']='completed'
        except (OSError,ValueError,KeyError,InterruptedError) as exc:
            error=str(exc);row.update(status='failed',error=error)
            for item in items:item['response']={'returncode':125,'stderr':error,'patch':None}
        finally:
            if proc and proc.poll() is None:
                try:proc.terminate()
                except ProcessLookupError:pass
                try:proc.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    try:proc.kill()
                    except ProcessLookupError:pass
                    proc.wait()
            if proc:
                for stream in [proc.stdout,proc.stderr]:
                    if stream:stream.close()
            row.update(returncode=code,finished_monotonic=time.monotonic(),wall_seconds=time.monotonic()-started)
            try:
                (directory/'result.json').write_text(json.dumps(row,indent=2))
            except OSError as exc:
                row.update(status='failed',returncode=125,error=str(exc))
                for item in items:item['response']={'returncode':125,'stderr':str(exc),'patch':None}
            finally:
                for item in items:item['event'].set()

    def close(self):
        with self.condition:
            self.stopped=True;self.condition.notify_all()
            for item in self.pending.values():
                item['response']={'returncode':130,'stderr':'Boundary execution stopped','patch':None}
                item['event'].set()
            channels=list(self.channels)
        self.listener.close()
        for channel in channels:
            try:channel.shutdown(socket.SHUT_RDWR)
            except OSError:pass
        self.accept_thread.join(timeout=1);self.schedule_thread.join(timeout=1)
        self.pool.shutdown(wait=True,cancel_futures=True)
        for thread in self.handlers:thread.join(timeout=1)
        receipt={'schema':'qcp.boundary-coordination.v1','native_arrivals':self.peers,
                 'adapter_batches':len(self.batches),'batches':self.batches,
                 'output_dir':str(self.output),
                 'active_client_threads':sum(t.is_alive() for t in self.handlers),
                 'pending_native_arrivals':len(self.pending),
                 'live_adapter_batches':sum(row['status']=='running' for row in self.batches),
                 'scope':'Owned function frontier; shared adapter permits are acquired once per batch'}
        (self.output/'result.json').write_text(json.dumps(receipt,indent=2))
        return receipt


def client():
    path=os.environ.get('QCP_HYBRID_NL_BOUNDARY_FILE')
    if not path:raise ValueError('Boundary worker did not supply a batch input file')
    description=json.loads(Path(path).read_text())
    channel=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM)
    try:
        channel.connect('\0'+os.environ['QCP_BOUNDARY_COORDINATOR'])
        send(channel,{'owner':os.environ['QCP_BOUNDARY_OWNER'],
                      'task_id':os.environ.get('QCP_UPDATER_TASK_ID','0'),'description':description})
        response=receive(channel)
        if response['returncode']:
            print(response['stderr'],file=sys.stderr);return response['returncode']
        print(json.dumps(response['patch'],ensure_ascii=False));return 0
    finally:channel.close()


if __name__=='__main__':
    try:raise SystemExit(client())
    except (OSError,ValueError,KeyError,EOFError) as exc:
        print('Boundary coordination failed: '+str(exc),file=sys.stderr);raise SystemExit(125)
