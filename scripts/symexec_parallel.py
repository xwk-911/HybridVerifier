"""Isolated function execution and a shared updater limit for run_symexec."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import math
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import threading
import time
import uuid
import proof_dependencies
from adaptive_execution import AdaptiveAdmission, feedback, oom_kills, transient_failure


def output_command(command: list[str], output: Path) -> list[str]:
    """Redirect every launcher-owned artifact to a worker directory."""
    flags = {
        "--dump-smt-vc-file": "smt-vc.txt",
        "--execution-log": "execution.txt",
        "--json-debug-file": "result.full.json",
        "--state-events-file": "states.jsonl",
        "--coq-output-dir": None,
    }
    result = []
    for word in command:
        key = word.split("=", 1)[0]
        if key in flags:
            target = output / flags[key] if flags[key] else output
            word = f"{key}={target}"
        result.append(word)
    return result


def run(command: list[str], cwd: Path, env: dict[str, str], output: Path,
        function_jobs: int | None, updater_jobs: int | None, branch_jobs: int = 1,
        task_jobs: int | None = None, deadline: float | None = None,
        pending_mode: str = 'off') -> int:
    invocation_started = time.monotonic()
    automatic = function_jobs is None
    output.mkdir(parents=True, exist_ok=True)
    (output / "result.json").write_text(json.dumps({
        "schema": "qcp.function-batch.v1", "execution_complete": False,
        "status": "running", "pending_mode": pending_mode, "functions": [],
    }, indent=2) + "\n")
    # Discovery uses the real parser and full include/logic context. No regex
    # extraction of functions and no edited/reduced source files.
    discovery_dir = output / "discovery"
    discovery_dir.mkdir(exist_ok=True)
    discovery = output_command(command, discovery_dir)
    discovery = [w for w in discovery if not w.startswith("--coq-output-dir=")]
    if "--no-coq-gen" not in discovery:
        discovery.append("--no-coq-gen")
    discovery.append("--list-functions")
    if sys.platform=='linux':
        from native_branch import NativeFunctionExecution
        discovery_owner=NativeFunctionExecution(1,1)
        try:
            discovery_code,_=discovery_owner.invoke(discovery,cwd,env,discovery_dir,
                deadline if deadline is not None else (300 if branch_jobs>1 else None),
                stdout_path=discovery_dir/'functions.json',stderr_path=discovery_dir/'stderr.txt')
        except KeyboardInterrupt:
            (output/'result.json').write_text(json.dumps({'schema':'qcp.function-batch.v1',
                'execution_complete':False,'pending_mode':pending_mode,
                'error':'function discovery interrupted','functions':[]})+'\n')
            raise
        (discovery_dir/'ownership.json').write_text(json.dumps(discovery_owner.receipt,indent=2)+'\n')
        probe=subprocess.CompletedProcess(discovery,discovery_code,(discovery_dir/'functions.json').read_bytes())
    else:
        with (discovery_dir / "stderr.txt").open("w") as stderr:
            probe = subprocess.run(discovery, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                   stdout=subprocess.PIPE, stderr=stderr)
        (discovery_dir / "functions.json").write_bytes(probe.stdout)
    names = None
    try:
        names = json.loads(probe.stdout)
        if (probe.returncode or not isinstance(names, list) or
            not all(isinstance(n, str) and re.fullmatch(r"[A-Za-z_]\w*", n, re.ASCII)
                    for n in names) or len(set(names)) != len(names)):
            raise ValueError("invalid function discovery")
    except ValueError:
        print(f"Function discovery failed; inspect {discovery_dir}", file=sys.stderr)
        # Do not leave a previous successful aggregate looking current.
        (output / "result.json").write_text(json.dumps({
            "schema": "qcp.function-batch.v1", "execution_complete": False,
            "pending_mode": pending_mode,
            "error": "function discovery failed", "functions": [],
            "discovery": {"exit_code": probe.returncode,
                          "result": names if isinstance(names, dict) else None,
                          "raw_output": "discovery/functions.json"},
        }, indent=2) + "\n")
        trace = discovery_dir / "execution.txt"
        if trace.exists():
            (output / "execution.txt").write_bytes(trace.read_bytes())
        else:
            (output / "execution.txt").write_text(
                "Function discovery failed before per-function symbolic execution.\n"
                "See discovery/functions.json and discovery/stderr.txt.\n")
        return probe.returncode or 1

    admission = AdaptiveAdmission(output / 'adaptive-scheduling.json', len(names), updater_jobs) if automatic else None
    function_jobs = admission.maximum if automatic else function_jobs
    updater_jobs = updater_jobs or function_jobs
    task_jobs = task_jobs or max(function_jobs, branch_jobs)
    execution_deadline = invocation_started + deadline if automatic and deadline is not None else float('inf')
    owned_running=set()
    legacy_running=set()
    mutex = threading.Lock()
    stopped = threading.Event()
    started = time.monotonic()

    def attempt(item: tuple[int, str], directory: Path, timeout) -> dict:
        index, name = item
        directory.mkdir(parents=True, exist_ok=True)
        child_command = [*output_command(command, directory), f"--function={name}"]
        begin = time.monotonic()
        error = None
        code = 1
        data = None
        branch_receipt=None
        infrastructure_failure = None
        initial_oom_kills = oom_kills()
        with (directory / "result.json").open("w") as stdout, \
             (directory / "qcp.log.jsonl").open("w") as stderr:
            try:
                if sys.platform!='linux' and branch_jobs==1:
                    with mutex:
                        if stopped.is_set():return {'name':name,'exit_code':130,'error':'cancelled'}
                        process=subprocess.Popen(child_command,cwd=cwd,env=limited_env,
                            stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr,start_new_session=True)
                        legacy_running.add(process)
                    code=process.wait()
                    with mutex:legacy_running.discard(process)
                else:
                    from native_branch import NativeBranchExecution,NativeFunctionExecution
                    executor_class=NativeBranchExecution if branch_jobs>1 else NativeFunctionExecution
                    executor=executor_class(branch_jobs,task_jobs,updater_jobs,execution_slots)
                    with mutex:
                        if stopped.is_set():
                            return {'name':name,'exit_code':130,'error':'cancelled'}
                        owned_running.add(executor)
                    try:
                        child_env=limited_env
                        if branch_jobs>1:
                            # Full witnesses are necessary to aggregate every
                            # branch's debt; compact native JSON omits them.
                            if '--full-json' not in child_command:child_command.append('--full-json')
                            if not any(w.startswith('--state-events-file=') for w in child_command):
                                child_command.append(f'--state-events-file={directory / "states.jsonl"}')
                            child_env={**limited_env,'QCP_UPDATER_ANALYSIS_ID':uuid.uuid4().hex}
                            child_env={k:v for k,v in child_env.items() if not k.startswith('QCP_QUERY_')}
                        effective_deadline=(timeout if timeout is not None else 300) if branch_jobs>1 else timeout
                        code,_=executor.invoke(child_command,cwd,child_env,directory,effective_deadline)
                        branch_receipt=executor.receipt
                        raw=directory/'native-result.json';log=directory/'stderr.log'
                        stdout.write(raw.read_text() if raw.exists() else '{}');stdout.flush()
                        stderr.write(log.read_text() if log.exists() else str(executor.receipt.get('error','')));stderr.flush()
                    finally:
                        with mutex:owned_running.discard(executor)
            except OSError as exc:
                error = str(exc)
                infrastructure_failure = transient_failure(1, exception=exc)
        try:
            data = json.loads((directory / "result.json").read_text())
            if not isinstance(data, dict):
                raise ValueError("expected an object")
        except (ValueError, OSError) as exc:
            error = error or f"invalid JSON result: {exc}"
            code = code or 1
        proof_graph=proof_dependencies.audit(data)
        if not proof_graph['valid']:
            error=error or 'invalid native proof dependency graph'
            code=code or 2
        record = {
            "name": name, "exit_code": code, "wall_seconds": time.monotonic() - begin,
            "output_dir": str(directory.relative_to(output)), "result": data,
            "proof_dependency_graph": proof_graph,
        }
        if error:
            record["error"] = error
        if branch_receipt is not None:record['branch_execution' if branch_jobs>1 else 'owned_execution']=branch_receipt
        if code:
            infrastructure_failure = infrastructure_failure or transient_failure(
                code, error or (branch_receipt or {}).get('error', ''))
            if code in {-9, 137} and oom_kills() > initial_oom_kills:
                infrastructure_failure = 'resource_pressure'
        record['infrastructure_failure'] = infrastructure_failure
        print(f"Function {name}: exit {code}", file=sys.stderr, flush=True)
        return record

    def worker(item):
        if not automatic:
            return attempt(item, output / 'functions' / f'{item[0]:04d}_{item[1]}', deadline)
        directory = output / 'functions' / f'{item[0]:04d}_{item[1]}'
        began = time.monotonic()
        attempts = []
        for number in range(3):
            if not admission.acquire(stopped, execution_deadline):
                record = {'name': item[1], 'exit_code': 130 if stopped.is_set() else 124,
                          'error': 'Automatic function admission cancelled or invocation budget exhausted',
                          'output_dir': str(directory.relative_to(output)), 'result': None}
                break
            try:
                remaining = execution_deadline - time.monotonic()
                target = directory if number == 0 else directory / 'retries' / f'attempt-{number+1:04d}'
                record = attempt(item, target, remaining if math.isfinite(remaining) else None)
            finally:
                admission.release()
            attempts.append({k: v for k, v in record.items() if k != 'result'})
            if record['exit_code'] == 0:
                feedback(admission.path)
                break
            if record.get('infrastructure_failure') != 'resource_pressure':
                break
            feedback(admission.path, 'resource_pressure')
        record.update(attempts=attempts, wall_seconds=time.monotonic()-began,
                      budget_scope='shared invocation deadline; admission, attempts and retries do not reset it')
        directory.mkdir(parents=True, exist_ok=True)
        (directory / 'attempts.json').write_text(json.dumps(attempts, indent=2)+'\n')
        return record

    with tempfile.TemporaryDirectory(prefix="qcp-updater-slots-") as slots:
        execution_slots=Path(slots)/'execution'
        execution_slots.mkdir()
        limited_env = env.copy()
        limited_env.update({
            "QCP_UPDATER_LIMIT_DIR": slots,
            "QCP_UPDATER_LIMIT_JOBS": str(updater_jobs),
            "QCP_UPDATER_ORIGINAL_CMD": env["QCP_HYBRID_NL_UPDATE_CMD"],
            "QCP_HYBRID_NL_UPDATE_CMD": shlex.join(
                [sys.executable, str(Path(__file__).with_name("hybrid_updater_limit.py"))]),
        })
        if admission:
            limited_env['QCP_ADAPTIVE_STATE'] = str(admission.path.resolve())
            limited_env['QCP_EXECUTION_DEADLINE'] = str(execution_deadline)
        with ThreadPoolExecutor(max_workers=min(function_jobs,task_jobs)) as pool:
            try:
                # map preserves source order despite arbitrary completion order.
                results = list(pool.map(worker, enumerate(names)))
            except BaseException:
                stopped.set()
                with mutex:
                    for executor in owned_running:executor.cancel()
                    for process in legacy_running:
                        try:os.killpg(process.pid,signal.SIGKILL)
                        except ProcessLookupError:pass
                (output / "result.json").write_text(json.dumps({
                    "schema": "qcp.function-batch.v1", "execution_complete": False,
                    "pending_mode": pending_mode,
                    "error": "execution interrupted", "functions": [],
                }, indent=2) + "\n")
                raise

    complete = all(r["exit_code"] == 0 and not r.get("error") for r in results)
    aggregate = {
        "schema": "qcp.function-batch.v1",
        "execution_complete": complete,
        "pending_mode": pending_mode,
        "function_jobs": function_jobs, "updater_jobs": updater_jobs,
        "branch_jobs":branch_jobs,"task_jobs":task_jobs,
        "wall_seconds": time.monotonic() - started, "functions": results,
        "function_scheduling": 'automatic' if automatic else 'explicit_diagnostic_limit',
    }
    if admission:
        aggregate['adaptive_scheduling'] = json.loads(admission.path.read_text())
    (output / "result.json").write_text(json.dumps(aggregate, ensure_ascii=False, indent=2) + "\n")
    with (output / "execution.txt").open("w") as stream:
        for record in results:
            trace = output / record["output_dir"] / "execution.txt"
            stream.write(f"\n# Function {record['name']} — {trace.relative_to(output)}\n")
            if trace.exists():
                stream.write(trace.read_text())
    return 0 if complete else 1
