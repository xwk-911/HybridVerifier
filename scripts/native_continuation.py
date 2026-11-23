"""Owned, bounded-lifetime native COW continuation for a query sequence.

The live process is the checkpoint. Exported JSON is never a resume format.
Every request still checks complete input and adapter dependencies in the query
controller. A changed context or an already observed target executes afresh.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import select
import signal
import socket
import subprocess
import time
import uuid

import input_snapshot

ARTIFACTS = ('native-result.json', 'states.jsonl', 'execution.txt', 'stderr.log')


def semantic_context(binding, snapshot):
    context = copy.deepcopy(binding)
    for key in ('line', 'column', 'position', 'deadline'):
        context['selection'].pop(key, None)
    return context, snapshot


class NativeContinuation:
    def __init__(self):
        self.process = self.socket = self.origin = self.context = None
        self.id = uuid.uuid4().hex
        self.owner_token = None
        self.generation = 0
        self.receipt = None
        self.owned_process_ids = set()
        self.artifacts = None
        self.capture_origin = self.capture_structure_sha256 = None
        self.source_edit_history = []
        self.source_edit_protocol = 0
        self.statement_edit_protocol = 0
        self.checkpoint_edit_protocol = 0
        self.condition_edit_protocol = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def close(self):
        owned = self._owned_processes() if self.owner_token else []
        if self.socket:
            try:
                self.socket.sendall(b'close\n')
            except OSError:
                pass
            self.socket.close()
            self.socket = None
        if self.process:
            process = self.process
            if process.poll() is None:
                try:
                    process.wait(timeout=.15)  # Paused parents exit on EOF/close.
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        process.wait()
            self.process = None
        self.context = None
        self.artifacts = None
        self.capture_origin = self.capture_structure_sha256 = None
        self.source_edit_history = []
        self.source_edit_protocol = 0
        self.statement_edit_protocol = 0
        self.checkpoint_edit_protocol = 0
        self.condition_edit_protocol = 0
        # Adapter/provider sessions may have their own process groups. Give
        # their cancellation handlers time to reap children, then stop any
        # remaining owned processes through identity-stable Linux pidfds.
        poll = select.poll()
        pending = set(owned)
        for fd in pending:poll.register(fd,select.POLLIN)
        for fd in pending:
            try:signal.pidfd_send_signal(fd,signal.SIGTERM)
            except ProcessLookupError:pass
        until = time.monotonic()+2
        try:
            while pending and time.monotonic()<until:
                for fd,_ in poll.poll(max(1,int((until-time.monotonic())*1000))):
                    pending.discard(fd);poll.unregister(fd)
            for fd in pending:
                try:signal.pidfd_send_signal(fd,signal.SIGKILL)
                except ProcessLookupError:pass
            until=time.monotonic()+1
            while pending and time.monotonic()<until:
                for fd,_ in poll.poll(max(1,int((until-time.monotonic())*1000))):
                    pending.discard(fd);poll.unregister(fd)
        finally:
            for fd in owned:os.close(fd)
            self.owner_token=None

    def _owned_processes(self):
        # The environment tag survives reparenting if native execution dies.
        # A PPid-only tree scan would lose adapter/provider sessions on a crash.
        token=('QCP_NATIVE_CONTINUATION_TOKEN='+self.owner_token).encode()
        handles=[]
        for entry in Path('/proc').iterdir():
            if not entry.name.isdigit():continue
            try:
                before=(entry/'stat').read_text().rsplit(')',1)[1].split()[19]
                if token not in (entry/'environ').read_bytes().split(b'\0'):continue
                fd=os.pidfd_open(int(entry.name))
                try:
                    after=(entry/'stat').read_text().rsplit(')',1)[1].split()[19]
                    if before==after:
                        handles.append(fd);fd=None
                        self.owned_process_ids.add(int(entry.name))
                finally:
                    if fd is not None:os.close(fd)
            except (OSError,IndexError):continue
        return handles

    def _line(self, deadline):
        line = bytearray()
        while len(line) < 128:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError('Native continuation deadline')
            self.socket.settimeout(remaining)
            byte = self.socket.recv(1)
            if not byte:
                return None
            line.extend(byte)
            if byte == b'\n':
                return line.decode('ascii').rstrip('\n')
        raise ValueError('Invalid native continuation response')

    def _artifact_bytes(self, name):
        with input_snapshot.regular_input(self.origin / name) as stream:
            info = os.fstat(stream.fileno())
            raw = stream.read(info.st_size + 1)
        if len(raw) != info.st_size:
            raise ValueError('Continuation observation changed while reading')
        return raw, (info.st_dev, info.st_ino, info.st_size,
                     hashlib.sha256(raw).hexdigest())

    def _capture_artifacts(self):
        artifacts = {}
        for name in ARTIFACTS:
            try:
                _, artifacts[name] = self._artifact_bytes(name)
            except FileNotFoundError:
                if name in {'native-result.json', 'states.jsonl'}:
                    raise ValueError('Continuation observation is incomplete')
        return artifacts

    def _artifacts_match(self):
        try:
            return self.artifacts is not None and self._capture_artifacts() == self.artifacts
        except (OSError, ValueError):
            return False

    def _export(self, output, *, partial=False, expected=None):
        if output == self.origin:
            return
        for name in ARTIFACTS:
            try:
                raw, descriptor = self._artifact_bytes(name)
                if expected is not None and expected.get(name) != descriptor:
                    raise ValueError('Continuation observation changed during export')
                (output / name).write_bytes(raw)
            except FileNotFoundError:
                continue
            except (OSError, ValueError):
                if not partial:
                    raise

    def invoke(self, command, cwd, env, output, timeout, binding, snapshot, selection):
        deadline = time.monotonic() + timeout
        context = semantic_context(binding, snapshot)
        reason = 'no_live_checkpoint'
        resumed = False
        edit_receipt = None
        try:
            if self.process and self.process.poll() is None:
                if output == self.origin or output in self.origin.parents or self.origin in output.parents:
                    reason = 'output_tree_reused'
                elif not self._artifacts_match():
                    # The saved C stack still owns the original open files.
                    # A same-byte pathname replacement is unsafe too: further
                    # native writes would go to the detached original inode.
                    reason = 'checkpoint_artifacts_changed'
                else:
                    records = str(output / 'updater')
                    config = env.get('QCP_UPDATER_CONFIG','')
                    if any('\n' in p or '\0' in p or len(os.fsencode(p)) > 8000 for p in (records,config)):
                        raise ValueError('Continuation output path cannot be encoded')
                    position = selection['position']
                    message = f"next 2 {selection['line']} {selection['column'] or 0} {position}\n{records}\n{config}\n".encode()
                    if self.context != context:
                        message = None
                        reason = 'dependencies_changed'
                        if ((env.get('QCP_NATIVE_LITERAL_EDITS') == '1' and self.source_edit_protocol in (4,5)) or
                                (env.get('QCP_NATIVE_STATEMENT_EDITS') == '1' and self.statement_edit_protocol == 6)):
                            if env.get('QCP_NATIVE_STATEMENT_EDITS') == '1' and self.statement_edit_protocol == 6:
                                import statement_edit_continuation as edits
                            else:
                                import literal_edit_continuation as edits
                            try:
                                edit_receipt = edits.plan(self, context, env, output)
                                message = edits.message(selection, env, output, edit_receipt)
                            except (OSError, ValueError, KeyError, StopIteration) as exc:
                                reason = 'source_edit_rejected: ' + str(exc)
                    if message is not None:
                        if time.monotonic() >= deadline:
                            raise TimeoutError('Source-edit planning exceeded the continuation deadline')
                        self.socket.sendall(message)
                        response = self._line(deadline)
                        if response == (f"resuming {edit_receipt.get('protocol',4)}" if edit_receipt else 'resuming 2'):
                            resumed = True
                            if edit_receipt:
                                edit_receipt['transfer_status'] = 'native_accepted'
                                self.context = context
                                self.source_edit_history.append(edit_receipt)
                        elif response == 'cannot_resume':
                            reason = 'native_source_edit_rejected' if edit_receipt else 'target_already_observed_or_absent'
                        else:
                            raise ValueError('Invalid continuation acknowledgement: ' + repr(response))
                if not resumed:
                    self.close()
            if not resumed:
                self.close()
                parent, child = socket.socketpair()
                self.socket = parent
                self.origin = output
                self.owner_token=uuid.uuid4().hex
                native_env = {**env, 'QCP_NATIVE_CONTINUATION_FD': str(child.fileno()),
                    'QCP_NATIVE_CONTINUATION_TOKEN':self.owner_token}
                try:
                    with (output / 'native-result.json').open('wb') as stdout, (output / 'stderr.log').open('wb') as stderr:
                        self.process = subprocess.Popen(command, cwd=cwd, env=native_env,
                            stdout=stdout, stderr=stderr, stdin=subprocess.DEVNULL,
                            pass_fds=(child.fileno(),), start_new_session=True)
                finally:
                    child.close()
                self.context = context
                self.generation = 0
            response = self._line(deadline)
            if response is None:
                # Pruned paths deliberately disallow a checkpoint. Native still
                # exports its ordinary result before exiting and closing IPC.
                remaining = max(.001, deadline - time.monotonic())
                code = self.process.wait(timeout=remaining)
                live = False
            elif response.startswith('snapshot 2 ') and len(response.split())==3:
                code = int(response.split()[2])
                self.generation += 1
                live = code == 0
            else:
                raise ValueError('Invalid native snapshot response')
            observed = self._capture_artifacts() if code == 0 else None
            if resumed and observed is not None:
                if any(observed.get(name, ())[:2] != descriptor[:2]
                       for name, descriptor in self.artifacts.items()):
                    raise ValueError('Continuation observation file replaced during execution')
            self._export(output, expected=observed)
            if live:
                self.artifacts = observed
                # Capture locations are controller metadata, never native state.
                with input_snapshot.regular_input(output / 'structure.json') as stream:
                    self.capture_structure_sha256 = hashlib.sha256(stream.read()).hexdigest()
                self.capture_origin = output
                with input_snapshot.regular_input(output / 'native-result.json') as stream:
                    native = json.load(stream)
                summary = native.get('program_point_query', {})
                self.source_edit_protocol = summary.get('source_edit_protocol', 0)
                self.statement_edit_protocol = summary.get('statement_edit_protocol', 0)
                self.checkpoint_edit_protocol = summary.get('checkpoint_edit_protocol', 0)
                self.condition_edit_protocol = summary.get('condition_edit_protocol', 0)
                if self.source_edit_history and (
                        summary.get('source_edit_generation') != len(self.source_edit_history) or
                        summary.get('source_edit_count') != sum(len(r['edits']) for r in self.source_edit_history) or
                        summary.get('source_sha256') != binding['source']['sha256'] or
                        summary.get('input_snapshot_sha256') != snapshot):
                    raise ValueError('Native edited-source receipt does not match the live execution')
            self.receipt = dict(schema='qcp.native-continuation.v2',
                status='resumed' if resumed else 'cold', cold_reason=None if resumed else reason,
                session=self.id, generation=self.generation, live=live,
                origin_output=str(self.origin), native_pid=self.process.pid,
                proof_status='not_claimed')
            if self.source_edit_history:
                self.receipt['source_edit_reuse'] = copy.deepcopy(self.source_edit_history)
            if not live:
                self.close()
            return code, False
        except (TimeoutError, socket.timeout, subprocess.TimeoutExpired):
            self.close()
            self._export(output, partial=True)
            self.receipt = dict(schema='qcp.native-continuation.v2', status='timeout', live=False,
                                proof_status='not_claimed')
            return 124, True
        except (OSError,ValueError) as exc:
            pid=self.process.pid if self.process else None
            self.close()
            self._export(output, partial=True)
            self.receipt=dict(schema='qcp.native-continuation.v2',status='execution_error',
                live=False,native_pid=pid,error=str(exc),proof_status='not_claimed')
            return 2,False
        except BaseException:
            self.close()
            raise
