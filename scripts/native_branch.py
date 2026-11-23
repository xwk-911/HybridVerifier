"""Bounded real native branch workers; observations are never resume states.

Each fork owns its actual C interpreter/solver environment. Native permits are
shared across its task tree; adapter permits use the independent existing pool.
Only complete, consistent worker observations can complete a point query.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import copy
import ctypes
import fcntl
import hashlib
import json
import os
from pathlib import Path
import select
import shlex
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import uuid

import input_snapshot
from native_continuation import NativeContinuation

_subreaper_lock=threading.Lock()
_subreaper_count=0
_subreaper_previous=None


class Subreaper:
    def __enter__(self):
        global _subreaper_count,_subreaper_previous
        with _subreaper_lock:
            if not _subreaper_count:
                libc=ctypes.CDLL(None,use_errno=True);value=ctypes.c_int()
                if libc.prctl(37,ctypes.byref(value),0,0,0) or libc.prctl(36,1,0,0,0):
                    raise OSError(ctypes.get_errno(),'Cannot enable native worker adoption')
                _subreaper_previous=value.value
            _subreaper_count+=1
        return self
    def __exit__(self,*_):
        global _subreaper_count
        with _subreaper_lock:
            _subreaper_count-=1
            if not _subreaper_count:
                libc=ctypes.CDLL(None,use_errno=True)
                if libc.prctl(36,_subreaper_previous,0,0,0):
                    raise OSError(ctypes.get_errno(),'Cannot restore child-subreaper setting')


def ready(fd):
    poll=select.poll();poll.register(fd,select.POLLIN)
    return bool(poll.poll(0))


def process_cpu_sample(fd):
    """Read a bound /proc/PID/stat descriptor without waiting/reaping a child.

    Only root utime/stime count. A provider/solver child's CPU is not symbolic
    execution CPU. The descriptor stays bound even if a PID is later reused.
    Missing observations must not change execution or become a zero estimate.
    """
    try:
        os.lseek(fd,0,os.SEEK_SET)
        raw=os.read(fd,16384).decode()
        pid=int(raw.split(' ',1)[0]);fields=raw.rsplit(')',1)[1].split()
        hz=os.sysconf('SC_CLK_TCK')
        if hz<=0:raise ValueError('Invalid clock tick frequency')
        user,system=int(fields[11]),int(fields[12])
        if min(user,system)<0:raise ValueError('Negative CPU ticks')
        return dict(available=True,pid=pid,start_ticks=int(fields[19]),
            user_ticks=user,system_ticks=system,ticks_per_second=hz,
            cpu_seconds=(user+system)/hz,complete=fields[0]=='Z',
            scope='owned command root process user+system CPU only; excludes all child processes; command identity determines the work represented')
    except (OSError,ValueError,IndexError,UnicodeError) as exc:
        return dict(available=False,complete=False,cpu_seconds=None,error=str(exc))


def output_command(command,output):
    flags={'--state-events-file':'states.jsonl','--execution-log':'execution.txt',
           '--json-debug-file':'result.full.json','--dump-smt-vc-file':'smt-vc.txt'}
    return [key+'='+str(output/flags[key]) if (key:=word.split('=',1)[0]) in flags else word for word in command]


def read_journal(path):
    if not path.exists():return []
    with input_snapshot.regular_input(path) as stream:raw=stream.read()
    return [json.loads(line) for line in raw.splitlines(keepends=True) if line.endswith(b'\n')]


class NativeBranchExecution:
    def __init__(self,branch_jobs=2,task_jobs=None,updater_jobs=1,shared_execution=None):
        self.branch_jobs=branch_jobs;self.task_jobs=task_jobs or branch_jobs;self.updater_jobs=updater_jobs
        if any(type(n) is not int or not 1<=n<=64 for n in [self.branch_jobs,self.task_jobs,self.updater_jobs]):
            raise ValueError('Native task/updater limits must be in 1..64')
        self.shared_execution=shared_execution
        self.owner=uuid.uuid4().hex;self.tasks={};self.lock=threading.RLock();self.changed=threading.Event()
        self.stopping=threading.Event();self.receipt=None;self.process=None;self.pool=None
        self.peak_tasks=0;self.tasks_total=0;self.children_status={};self.output=None
        self.listeners=set()
        self.cleanup_live_tasks=0;self.cleanup_live_owned=0;self.owned_process_ids=set()
        self.boundary_coordinator=None;self.boundary_receipt=None

    def _boundary_environment(self,cwd,env):
        if env.get('QCP_HYBRID_UPDATE_POLICY')!='boundary' or env.get('QCP_HYBRID_NL_UPDATE')!='external':
            return env
        from boundary_coordinator import BoundaryCoordinator
        self.boundary_coordinator=BoundaryCoordinator(self,cwd,env,self.output)
        return {**env,**self.boundary_coordinator.environment(),'QCP_UPDATER_TASK_ID':'0'}

    def _task(self,ident,pid,channel,output,parent=None,process=None):
        with self.lock:
            if self.stopping.is_set():
                if channel is not None:channel.close()
                raise InterruptedError('Native branch executor is stopping')
            task=dict(id=ident,pid=pid,socket=channel,output=output,parent=parent,
                      process=process,pidfd=os.pidfd_open(pid),done=False,finished=False,code=None,children=0)
            self.tasks[ident]=task;self.tasks_total+=1
            self.peak_tasks=max(self.peak_tasks,sum(not t['done'] for t in self.tasks.values()))
        return task

    def _line(self,task):
        data=bytearray()
        while len(data)<256:
            task['socket'].settimeout(max(.001,self.deadline-time.monotonic()))
            byte=task['socket'].recv(1)
            if not byte:return None
            data+=byte
            if byte==b'\n':return data.decode('ascii').rstrip('\n')
        raise ValueError('Invalid native task control message')

    def _split(self,source):
        if self.stopping.is_set():source['socket'].sendall(b'serial 1\n');return
        source['children']+=1;ident=source['id']+'.'+str(source['children'])
        if len(ident)>120:source['socket'].sendall(b'serial 1\n');return
        output=self.task_root/ident;output.mkdir(parents=True,exist_ok=False)
        # Native flushed every stream before sending split. Hash the actual
        # copied bytes while that source task is synchronously paused.
        prefix={}
        for name in ['states.jsonl','execution.txt','stderr.log']:
            path=source['output']/name
            if not path.exists():continue
            with input_snapshot.regular_input(path) as stream:
                size=os.fstat(stream.fileno()).st_size;raw=stream.read(size+1)
            if len(raw)!=size:raise ValueError('Branch prefix changed during copy')
            (output/name).write_bytes(raw);prefix[name]=hashlib.sha256(raw).hexdigest()
        listener=socket.socket(socket.AF_UNIX,socket.SOCK_STREAM)
        endpoint='qcp-branch-'+uuid.uuid4().hex
        listener.bind('\0'+endpoint);listener.listen(2)
        with self.lock:self.listeners.add(listener)
        try:
            message=f'{output}\n{endpoint}\n{ident}\n'
            if len(os.fsencode(str(output)))>7900 or '\n' in str(output):raise ValueError('Branch output path is too long or contains newline')
            source['socket'].sendall(message.encode())
            reply=self._line(source)
            if reply=='fork_failed 1':return
            parts=(reply or '').split()
            if len(parts)!=3 or parts[:2]!=['forked','1']:raise ValueError('Invalid native fork receipt')
            expected=int(parts[2])
            while True:
                listener.settimeout(max(.001,self.deadline-time.monotonic()))
                channel,_=listener.accept()
                pid,uid,_=struct.unpack('3i',channel.getsockopt(socket.SOL_SOCKET,socket.SO_PEERCRED,12))
                try:
                    proc=Path('/proc')/str(pid)
                    tag=('QCP_NATIVE_CONTINUATION_TOKEN='+self.owner).encode()
                    owned=(pid==expected and uid==os.getuid() and
                           int((proc/'stat').read_text().rsplit(')',1)[1].split()[1])==source['pid'] and
                           tag in (proc/'environ').read_bytes().split(b'\0'))
                except (OSError,ValueError,IndexError):owned=False
                if not owned:
                    channel.close()
                    if time.monotonic()>=self.deadline:raise TimeoutError('No owned native branch peer')
                    continue
                task=self._task(ident,pid,channel,output,source['id']);task['prefix_sha256']=prefix
                channel.sendall(b'attached 1\n')
                self.pool.submit(self._reader,task)
                break
        finally:
            with self.lock:self.listeners.discard(listener)
            listener.close()

    def _reader(self,task):
        try:
            while True:
                line=self._line(task)
                if line=='split 1':self._split(task)
                elif line=='draining 1':
                    with self.lock:task['draining']=True
                    self.changed.set()
                elif line and line.startswith('child 1 '):
                    parts=line.split()
                    if len(parts)!=4:raise ValueError('Invalid child exit receipt')
                    with self.lock:self.children_status[int(parts[2])]=int(parts[3])
                elif line and line.startswith('finished 1 '):
                    parts=line.split()
                    if len(parts)!=7:raise ValueError('Invalid native finish receipt')
                    task.update(finished=True,code=int(parts[2]),native_cpu_ns=int(parts[3]),scheduling_ns=int(parts[4]),
                                skipped_frontier=int(parts[5]),skipped_descriptors=int(parts[6]))
                    break
                elif line is None:
                    task.update(code=2,error='Native task closed control without a finish receipt');break
                else:raise ValueError('Unsupported native branch protocol')
        except (OSError,ValueError,TimeoutError) as exc:task.update(code=2,error=str(exc))
        finally:
            task['socket'].close()
            with self.lock:task['done']=True
            self.changed.set()

    def _close(self):
        self.stopping.set()
        if self.boundary_coordinator:
            self.boundary_receipt=self.boundary_coordinator.close()
            self.boundary_coordinator=None
        with self.lock:tasks=list(self.tasks.values());listeners=list(self.listeners)
        for listener in listeners:
            try:listener.shutdown(socket.SHUT_RDWR)
            except OSError:pass
        for task in tasks:
            if task['socket'] is None:continue
            try:task['socket'].shutdown(socket.SHUT_RDWR)
            except OSError:pass
        # Cancellation can race an adapter's Popen. Rescan after terminating
        # the native roots so late inherited provider sessions are owned too.
        adopted=set()
        for _ in range(3):
            owner=NativeContinuation();owner.owner_token=self.owner;owner.close()
            adopted.update(owner.owned_process_ids)
            if not owner.owned_process_ids:break
        if self.process:
            try:self.process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(self.process.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                self.process.wait()
        self.cleanup_live_tasks=sum(not ready(t['pidfd']) for t in tasks if t['pidfd'] is not None)
        final_owner=NativeContinuation();final_owner.owner_token=self.owner
        handles=final_owner._owned_processes()
        self.cleanup_live_owned=sum(not ready(fd) for fd in handles)
        for fd in handles:os.close(fd)
        self.owned_process_ids.update(adopted|final_owner.owned_process_ids)
        for task in tasks:
            if task['pidfd'] is not None:os.close(task['pidfd']);task['pidfd']=None
        for pid in adopted-{self.process.pid if self.process else None}:
            try:os.waitpid(pid,os.WNOHANG)
            except ChildProcessError:pass

    def cancel(self):
        # The invoke loop owns pidfds and cleanup; cancellation only signals it.
        self.stopping.set();self.changed.set()

    def _reserve_root(self,directory):
        # Reserve before Popen: queued functions must not create extra native
        # processes while all execution permits belong to branch workers.
        while not self.stopping.is_set():
            for index in range(self.task_jobs):
                fd=os.open(Path(directory)/str(index),os.O_RDWR|os.O_CREAT|os.O_NOFOLLOW,0o600)
                try:fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
                except BlockingIOError:os.close(fd);continue
                return fd
            if time.monotonic()>=self.deadline:raise TimeoutError('Native execution permit deadline')
            self.changed.wait(.01);self.changed.clear()
        raise InterruptedError('Native branch execution cancelled')

    def invoke(self,command,cwd,env,output,timeout):
        try:return self._invoke(command,cwd,env,output,timeout)
        except (OSError,ValueError,KeyError) as exc:
            self.receipt={'schema':'qcp.native-branch-execution.v1','error':str(exc),
                'tasks':self.tasks_total,'peak_tasks':self.peak_tasks,'live_tasks':0,
                'rows':[],'proof_status':'not_claimed'}
            output=Path(output)
            (output/'native-result.json').write_text('{}')
            (output/'states.jsonl').write_text('')
            (output/'stderr.log').write_text(str(exc)+'\n')
            return 2,False

    def _invoke(self,command,cwd,env,output,timeout):
        if self.tasks:raise ValueError('Native branch execution objects are single-query scopes')
        self.output=Path(output);self.deadline=time.monotonic()+timeout;timed_out=False;code=2
        base=self.output/'branch-tasks'
        if base.is_symlink():raise ValueError('Native branch output directory cannot be a symlink')
        base.mkdir(exist_ok=True)
        self.task_root=Path(tempfile.mkdtemp(prefix='execution-',dir=base))
        self.selection=None
        if env.get('QCP_QUERY_LINE'):self.selection=dict(file=str(Path(env['QCP_QUERY_FILE']).resolve()),line=int(env['QCP_QUERY_LINE']),
            column=int(env['QCP_QUERY_COLUMN']) if env.get('QCP_QUERY_COLUMN') else None,
            position=env['QCP_QUERY_POSITION'],function=next(w.split('=',1)[1] for w in command if w.startswith('--function=')))
        with Subreaper(),tempfile.TemporaryDirectory(prefix='qcp-native-slots-') as slots:
            slots=Path(slots)
            global_slots=self.shared_execution or slots/'execution';local=slots/'function';updater=slots/'updater'
            for directory in [global_slots,local,updater]:Path(directory).mkdir(parents=True,exist_ok=True)
            native_env={**env,'QCP_NATIVE_CONTINUATION_TOKEN':self.owner,
                'QCP_EXECUTION_LIMIT_DIR':str(global_slots),'QCP_EXECUTION_LIMIT_JOBS':str(self.task_jobs),
                'QCP_BRANCH_LIMIT_DIR':str(local),'QCP_BRANCH_LIMIT_JOBS':str(self.branch_jobs)}
            if not env.get('QCP_UPDATER_LIMIT_DIR'):
                native_env.update(QCP_UPDATER_LIMIT_DIR=str(updater),QCP_UPDATER_LIMIT_JOBS=str(self.updater_jobs),
                    QCP_UPDATER_ORIGINAL_CMD=env['QCP_HYBRID_NL_UPDATE_CMD'],
                    QCP_HYBRID_NL_UPDATE_CMD=shlex.join([sys.executable,str(Path(__file__).with_name('hybrid_updater_limit.py'))]))
            native_env=self._boundary_environment(cwd,native_env)
            parent,child=socket.socketpair();native_env['QCP_BRANCH_CONTROL_FD']=str(child.fileno())
            root_output=self.task_root/'0';root_output.mkdir(parents=True,exist_ok=False)
            permit=None
            try:
                permit=self._reserve_root(global_slots)
                native_env['QCP_EXECUTION_ROOT_SLOT_FD']=str(permit)
                with (root_output/'native-result.json').open('wb') as stdout,(root_output/'stderr.log').open('wb') as stderr:
                    self.process=subprocess.Popen(output_command(command,root_output),cwd=cwd,env=native_env,
                        stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr,pass_fds=(child.fileno(),permit),start_new_session=True)
                os.close(permit);permit=None
                child.close();root=self._task('0',self.process.pid,parent,root_output,process=self.process)
                self.pool=ThreadPoolExecutor(max_workers=self.branch_jobs)
                self.pool.submit(self._reader,root)
                while True:
                    with self.lock:tasks=list(self.tasks.values())
                    if self.stopping.is_set():break
                    if all(t['done'] and ready(t['pidfd']) for t in tasks) and self.process.poll() is not None:break
                    remaining=self.deadline-time.monotonic()
                    if remaining<=0:timed_out=True;break
                    self.changed.wait(min(.05,remaining));self.changed.clear()
                if self.stopping.is_set():code=130
                elif not timed_out:
                    root['kernel_exit_code']=self.process.returncode
                    if self.process.returncode:root['code']=self.process.returncode
                    for task in tasks:
                        if task['pid'] in self.children_status:
                            status=self.children_status[task['pid']];task['kernel_exit_code']=status
                            if status:task['code']=status
                    code=0 if all(t['code']==0 for t in tasks) else 2
            except TimeoutError as exc:
                self.receipt={'error':str(exc)};timed_out=True
            except (OSError,ValueError) as exc:
                self.receipt={'error':str(exc)};code=2
            finally:
                if permit is not None:os.close(permit)
                child.close();self._close()
                if self.pool:self.pool.shutdown(wait=True,cancel_futures=True)
            try:self._aggregate(command,cwd,code,timed_out)
            except (OSError,ValueError,KeyError,TypeError) as exc:
                code=2;self.receipt={**(self.receipt or {}),'aggregation_error':str(exc)}
            if code==0 and (not self.receipt.get('complete_tasks') or self.cleanup_live_tasks or self.cleanup_live_owned):code=2
            self.receipt={**(self.receipt or {}),'schema':'qcp.native-branch-execution.v1',
                'tasks':self.tasks_total,'peak_tasks':self.peak_tasks,'task_limit':self.task_jobs,
                'branch_limit':self.branch_jobs,'updater_limit':self.updater_jobs,
                'live_tasks':self.cleanup_live_tasks,'live_owned_processes':self.cleanup_live_owned,
                'owned_process_ids':sorted(self.owned_process_ids),
                'boundary_coordination':self.boundary_receipt,
                'proof_status':'not_claimed'}
            return (124 if timed_out else code),timed_out

    def _aggregate(self,command,cwd,code,timed_out):
        events={};raws=[];rows=[]
        complete=code==0 and not timed_out and bool(self.tasks) and all(t['finished'] for t in self.tasks.values())
        for ident,task in sorted(self.tasks.items()):
            try:
                with input_snapshot.regular_input(task['output']/'native-result.json') as stream:raw=json.load(stream)
            except (OSError,ValueError):raw={};complete=False
            local=read_journal(task['output']/'states.jsonl')
            ancestors={'.'.join(ident.split('.')[:n]) for n in range(1,len(ident.split('.'))+1)}
            for event in local:
                if event.get('task_id') not in ancestors:raise ValueError('Foreign task event in native journal')
                key=(event['task_id'],event['event'])
                if key in events and events[key]!=event:raise ValueError('Copied prefix event changed')
                events[key]=event
            raws.append((ident,raw,local))
            rows.append({k:v for k,v in task.items() if k not in {'socket','process','pidfd','output'}}|{'output':str(task['output'])})
        merged=copy.deepcopy(raws[0][1]) if raws else {}
        merged['manual_obligations']=[{**vc,'task_id':ident} for ident,raw,_ in raws for vc in (raw.get('manual_obligations') or [])]
        hybrid=merged.get('hybrid_verification') or {};merged['hybrid_verification']=hybrid
        hybrid['HybridObligation']=[{**vc,'task_id':ident} for ident,raw,_ in raws for vc in ((raw.get('hybrid_verification') or {}).get('HybridObligation') or [])]
        hybrid['nl_state_updates']=[{**update,'task_id':ident} for ident,raw,_ in raws for update in ((raw.get('hybrid_verification') or {}).get('nl_state_updates') or [])]
        # Full task results retain every local witness/ledger and copied prefix.
        merged['branch_tasks']=[dict(task_id=ident,native=raw) for ident,raw,_ in raws]
        merged['symbolic_verified']=False
        # Every exported witness remains in its task scope, including common
        # prefix obligations. Totals are conservative sums, never root-only.
        merged['WitnessList']=[{**w,'task_id':ident} for ident,raw,_ in raws for w in (raw.get('WitnessList') or [])]
        merged['branch_errors']=[dict(task_id=ident,error=raw.get('errormessage')) for ident,raw,_ in raws if raw.get('errormessage')]
        for key in ('manual_obligation_count','covered_manual_obligation_count',
                    'uncovered_manual_obligation_count','unresolved_hybrid_obligation_count'):
            merged[key]=sum(raw.get(key,0) or 0 for _,raw,_ in raws)
        for key in ('has_manual_obligations','has_uncovered_manual_obligations'):
            merged[key]=any(raw.get(key) is True for _,raw,_ in raws)
        select_point=self.selection
        phases={'before':{'BEFORE statement','BEFORE expression'},'after':{'AFTER statement','AFTER expression'}}
        def arrivals(local):
            return [e for e in local if e.get('function')==select_point['function'] and
                e.get('line')==select_point['line'] and e.get('phase') in phases[select_point['position']] and
                e.get('file') and str((Path(cwd)/e['file']).resolve())==select_point['file'] and
                (select_point['column'] is None or e.get('column')==select_point['column']) and e.get('paths')]
        summaries=[]
        for ident,raw,local in (raws if select_point else []):
            native=raw.get('program_point_query') or {}
            if (native.get('schema')!='qcp.demand-query.v1' or type(native.get('observations')) is not int or
                    native.get('observations')!=len(arrivals(local)) or
                    native.get('target_reached') is not bool(arrivals(local))):
                complete=False
            complete=complete and native.get('point_analysis_complete') is True
            summaries.extend({**item,'task_id':ident} for item in (native.get('conditional_summaries') or []))
        observed=arrivals(events.values()) if select_point else []
        merged['verificationStatus']='branch_conditional' if complete else 'branch_incomplete'
        merged['result']=merged['verificationStatus']
        if select_point:merged['program_point_query']={**(merged.get('program_point_query') or {}),
            'schema':'qcp.demand-query.v1','point_analysis_complete':complete,
            'target_reached':bool(observed),'observations':len(observed),
            'function_execution_complete':complete and all((raw.get('program_point_query') or {}).get('function_execution_complete') is True for _,raw,_ in raws),
            'conditional_summaries':summaries,'continuation_requested':False,'continuation_eligible':False,
            'branch_task_count':len(raws),'proof_status':'not_claimed'}
        (self.output/'native-result.json').write_text(json.dumps(merged,ensure_ascii=False))
        if any(w.startswith('--json-debug-file=') for w in command):
            (self.output/'result.full.json').write_text(json.dumps(merged,ensure_ascii=False))
        with (self.output/'states.jsonl').open('w') as stream:
            for event in events.values():stream.write(json.dumps(event,ensure_ascii=False)+'\n')
        for name in ('execution.txt','stderr.log','smt-vc.txt'):
            with (self.output/name).open('w') as stream:
                for ident,task in sorted(self.tasks.items()):
                    stream.write('\n# Native task '+ident+'\n')
                    path=task['output']/name
                    if path.exists():
                        with input_snapshot.regular_input(path) as src:stream.write(src.read().decode(errors='replace'))
        self.receipt={**(self.receipt or {}),'complete_tasks':complete,'rows':rows,
            'native_process_cpu_seconds':sum(t.get('native_cpu_ns',0) for t in self.tasks.values())/1e9,
            'native_scheduling_seconds':sum(t.get('scheduling_ns',0) for t in self.tasks.values())/1e9}


class NativeFunctionExecution(NativeBranchExecution):
    """Owned serial function scope, preserving the original native result.

    No branch control, shared allocator, journal aggregation or verification
    status rewrite is used. The controller holds its global execution permit
    through root exit and provider cleanup; the C process need not inherit it.
    """
    def invoke(self,command,cwd,env,output,timeout=None,*,stdout_path=None,stderr_path=None):
        if self.tasks:raise ValueError('Function execution objects are single-use')
        started=time.monotonic()
        self.deadline=started+timeout if timeout is not None else float('inf')
        self.output=Path(output);code=2;timed_out=False;permit=None
        cpu_fd=None;cpu_sample=None;queue_started=None;queue_finished=None;native_started=None
        dispatch_finished=None;cleanup_started=None;cleanup_finished=None
        stdout_path=Path(stdout_path) if stdout_path is not None else self.output/'native-result.json'
        stderr_path=Path(stderr_path) if stderr_path is not None else self.output/'stderr.log'
        with Subreaper(),tempfile.TemporaryDirectory(prefix='qcp-owned-root-') as private:
            try:
                stdout_path.write_bytes(b'');stderr_path.write_bytes(b'')
                queue_started=time.monotonic()
                permit=self._reserve_root(self.shared_execution or private)
                queue_finished=time.monotonic()
                native_env=self._boundary_environment(cwd,{**env,'QCP_NATIVE_CONTINUATION_TOKEN':self.owner})
                with stdout_path.open('wb') as stdout,stderr_path.open('wb') as stderr:
                    native_started=time.monotonic()
                    self.process=subprocess.Popen(command,cwd=cwd,
                        env=native_env,stdin=subprocess.DEVNULL,
                        stdout=stdout,stderr=stderr,start_new_session=True)
                task=self._task('0',self.process.pid,None,self.output,process=self.process)
                try:cpu_fd=os.open('/proc/'+str(self.process.pid)+'/stat',os.O_RDONLY|os.O_CLOEXEC)
                except OSError:pass
                while True:
                    # The pidfd signals death without reaping. Read the zombie's
                    # exact final root ticks BEFORE Popen.poll consumes it.
                    if ready(task['pidfd']):
                        if cpu_fd is not None:cpu_sample=process_cpu_sample(cpu_fd)
                        code=self.process.wait();break
                    if self.stopping.is_set():code=130;break
                    if time.monotonic()>=self.deadline:timed_out=True;code=124;break
                    self.changed.wait(.05);self.changed.clear()
                task.update(code=code,done=True,kernel_exit_code=self.process.poll())
            except TimeoutError as exc:
                self.receipt={'error':str(exc)};timed_out=True;code=124
            except (OSError,ValueError) as exc:
                self.receipt={'error':str(exc)};code=130 if self.stopping.is_set() else 2
            finally:
                dispatch_finished=time.monotonic()
                if queue_started is not None and queue_finished is None:queue_finished=dispatch_finished
                if cpu_sample is None and cpu_fd is not None:cpu_sample=process_cpu_sample(cpu_fd)
                if cpu_fd is not None:os.close(cpu_fd)
                cleanup_started=time.monotonic()
                self._close()
                cleanup_finished=time.monotonic()
                if permit is not None:os.close(permit)
                for task in self.tasks.values():task['kernel_exit_code']=self.process.returncode
            if not code and (self.cleanup_live_tasks or self.cleanup_live_owned):code=2
            self.receipt={**(self.receipt or {}),'schema':'qcp.owned-function-execution.v1',
                'control_finish_required':False,'native_result_aggregated':False,
                'tasks':self.tasks_total,'task_limit':self.task_jobs,'timed_out':timed_out,
                'live_tasks':self.cleanup_live_tasks,'live_owned_processes':self.cleanup_live_owned,
                'owned_process_ids':sorted(self.owned_process_ids),
                'boundary_coordination':self.boundary_receipt,
                'timing':dict(schema='qcp.owned-execution-timing.v1',process_started=self.process is not None,
                    execution_permit_wait_seconds=(queue_finished-queue_started) if queue_started is not None else 0,
                    execution_dispatch_seconds=(dispatch_finished-native_started) if native_started is not None else 0,
                    cleanup_seconds=cleanup_finished-cleanup_started,
                    scope_wall_seconds=time.monotonic()-started,
                    root_cpu=cpu_sample or dict(available=False,complete=False,cpu_seconds=None,
                        reason='process_not_started' if self.process is None else 'proc_stat_unavailable'),
                    wall_scope='permit wait, dispatch (spawn through exit/stop decision, including updater waits), and cleanup are separate phases; CPU is never elapsed minus updater time'),
                'rows':[{k:v for k,v in task.items() if k not in {'socket','process','pidfd','output'}} for task in self.tasks.values()]}
        return code,timed_out
