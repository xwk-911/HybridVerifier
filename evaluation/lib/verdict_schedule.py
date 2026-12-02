"""Single-owner registry and event-driven scheduling of speculative function proofs."""
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import difflib
import uuid
from itertools import combinations
from queue import Queue, Empty
import time

from lib.common import EventLogger, load_json, save_json
from lib.functions import TOKEN, call_graph, contracts, key, predicate_types
from lib.live import AttemptControl
from lib.verdict_worker import attempt


def run_case(run, case, worker=attempt):
    execution_id = uuid.uuid4().hex
    info = load_json(run / "run.json")
    cfg = info["config"]
    conc = cfg["concurrency"]
    if conc["align_worker_slots"]:
        raise ValueError("Live alignment backend is not configured")
    private = run / "controller" / case
    private.mkdir(parents=True, exist_ok=False)
    source = (run / "cases" / case / "workspace" / info["cases"][case]).read_text()
    graph, registry = call_graph(source), contracts(source)
    signatures = predicate_types(source)
    controls = {}
    futures = {}
    alpha_skips = []
    save_json(private / "call_graph.json", graph)
    versions = dict.fromkeys(graph, 0)
    save_json(private / "contracts.json", {"versions":versions,"contracts":registry})
    attempts = dict.fromkeys(graph, 0)
    history = {fn: [] for fn in graph}
    # Prioritize a caller together with its direct dependencies in the initial pool.
    queue = deque()
    for fn in sorted(graph, key=lambda f: -len(graph[f])):
        for target in [fn, *graph[fn]]:
            if target not in queue:
                queue.append(target)
    inbox = Queue()
    running, accepted, stale, demands = {}, {}, {}, {}
    intervals, conflicts, outcomes = [], [], []
    logger = EventLogger(run / "controller/events.jsonl")
    start = time.monotonic()
    deadline = start + cfg["case_timeout_seconds"]
    rounds = cfg["reconciliation"]["max_rounds"]
    status = "max_rounds"
    first = None

    def elapsed():
        return time.monotonic()-start

    def emit(event, **fields):
        logger.emit(event, case_id=case, execution_id=execution_id, elapsed_s=elapsed(), **fields)

    def enqueue(fn, *, priority=False):
        if fn not in queue and fn not in running and attempts[fn] < rounds:
            if priority:
                queue.appendleft(fn)
            else:
                queue.append(fn)

    def diff(old,new):
        return list(difflib.unified_diff(old.splitlines(), new.splitlines(), lineterm=""))

    def different(fn, dep, old, new):
        if key(old, signatures) != key(new, signatures):
            return True
        if old != new and TOKEN.findall(old) != TOKEN.findall(new):
            record = {"function": fn, "callee": dep, "attempt": attempts[fn],
                      "contract_diff": diff(old, new)}
            if record not in alpha_skips:
                alpha_skips.append(record)
                emit("alpha_equivalent_skipped", **record)
        return False

    def conflict(direction, trigger, target, old, new, detail):
        nonlocal first
        if first is None:
            first = elapsed()
        event = {"reconciliation_round": len(conflicts)+1, "direction": direction,
                 "comparison": "non_alpha_contract_change", "trigger_function": trigger, "invalidated_functions": [target],
                 "call_edge": [target, trigger] if direction == "upward" else [trigger, target],
                 "time_to_first_conflict_s": first, "contract_diff": diff(old,new),
                 "old_contract": old, "new_contract": new, "trigger": detail,
                 "wasted_vc_exports": 0, "wasted_proof_lines": 0, "total_tokens": 0,
                 "wall_seconds": elapsed(), "coqchk_passed": False}
        conflicts.append(event)
        emit("reconciliation", **event)
        return event

    def discard(fn, outcome, event):
        # Exactly one retirement for each discarded attempt; an in-flight invalidation
        # receives its final counters when that worker returns.
        event.update(wasted_vc_exports=outcome["exports"], wasted_proof_lines=outcome["proof_lines"],
                     total_tokens=outcome["total_tokens"], coqchk_passed=outcome["coqchk_passed"])
        emit("rollback_accounted", function=fn, attempt=outcome["attempt"], **event)

    def invalidate(fn, event):
        previous = accepted.pop(fn,None)
        if previous:
            discard(fn, previous, event)
        if fn in running and fn not in stale:
            stale[fn] = event
            if futures[fn].done():
                return
            job = running[fn]
            event["cancel_requested_s"] = elapsed()
            emit("cancel_requested", function=fn, attempt=job["attempt"],
                 reconciliation_round=event["reconciliation_round"])
            controls[fn].cancel()
        else:
            enqueue(fn, priority=True)

    def receive_assumptions(fn, index, assumed):
        if fn not in running or running[fn]["attempt"] != index:
            return
        running[fn]["assumed"] = assumed
        emit("assumptions_bound", function=fn, attempt=index, assumed=assumed)
        for dep, value in assumed.items():
            if fn not in stale and versions[dep] and different(fn, dep, value, registry[dep]):
                invalidate(fn,conflict("upward",dep,fn,value,registry[dep],"publication_before_binding"))

    def dispatch(pool, fn):
        attempts[fn] += 1
        idx = attempts[fn]
        job = {"function": fn, "attempt": idx, "start_s": elapsed(), "versions": versions.copy(),
               "assumed": {k: registry[k] for k in graph[fn] if registry[k]}}
        limit = min(deadline,time.monotonic()+cfg["worker"]["timeout_seconds"])
        job["deadline_s"] = limit - start
        controls[fn] = AttemptControl()
        running[fn] = job
        emit("dispatch", **job, state="WORK", active=len(running))
        pending = list(demands.get(fn, {}).values())
        def announce(name,index,assumed):
            inbox.put(("assumptions",name,index,assumed))
        future = pool.submit(worker, run, case, fn, idx, graph, registry.copy(), versions.copy(), pending,
                             limit, announce, history[fn][-1:], controls[fn])
        futures[fn] = future
        future.add_done_callback(lambda f: inbox.put(("finish",fn,idx,f)))

    with ThreadPoolExecutor(max_workers=conc["formal_worker_slots"]) as pool:
        try:
            while queue or running:
                if time.monotonic() >= deadline:
                    queue.clear()
                    for control in controls.values():
                        if not control.event.is_set():
                            control.cancel()
                while queue and len(running)<conc["formal_worker_slots"] and time.monotonic()<deadline:
                    dispatch(pool,queue.popleft())
                if not running:
                    break
                try:
                    kind, fn, idx, payload = inbox.get(timeout=max(.05,deadline-time.monotonic())
                                                      if time.monotonic()<deadline else 1)
                except Empty:
                    continue
                if kind == "assumptions":
                    receive_assumptions(fn,idx,payload)
                    continue
                futures.pop(fn)
                controls.pop(fn)
                job = running.pop(fn)
                job["end_s"] = elapsed()
                intervals.append(job)
                try:
                    result = payload.result()
                except Exception as exc:
                    result = {"attempt":idx,"function":fn,"exports":0,"proof_lines":0,"total_tokens":0,
                              "coqchk_passed":False,"error":repr(exc),"token_usage_complete":False}
                outcomes.append(result)
                history[fn].append({k: result.get(k) for k in ("error","contract","demand","receipt")})
                emit("attempt_finished", **job, result=result)
                if fn in stale:
                    event = stale.pop(fn)
                    if "cancel_requested_s" in event:
                        event["cancel_release_latency_s"] = job["end_s"] - event["cancel_requested_s"]
                        event["reclaimed_slot_budget_s"] = max(0, job["deadline_s"] - job["end_s"])
                        emit("slot_released", function=fn, attempt=idx,
                             cancel_release_latency_s=event["cancel_release_latency_s"],
                             reclaimed_slot_budget_s=event["reclaimed_slot_budget_s"])
                    discard(fn,result,event)
                    enqueue(fn, priority=True)
                    continue
                if time.monotonic() >= deadline:
                    continue
                if not result["coqchk_passed"]:
                    enqueue(fn)
                    continue
                request = result.get("demand")
                if request:
                    dep = request["callee"]
                    demands.setdefault(dep,{})[fn] = request
                    event = conflict("downward",fn,dep,result["assumed"][dep],request["requested_contract"],request)
                    invalidate(dep,event)
                    # The caller's conditional certificate may be reused if the demand is supplied exactly.
                    result["assumed"][dep] = request["requested_contract"]
                accepted[fn] = result
                new = result["contract"]
                if different(fn, fn, registry[fn], new) or not versions[fn]:
                    old = registry[fn]
                    registry[fn] = new
                    versions[fn] += 1
                    emit("supply", function=fn, version=versions[fn], contract_diff=diff(old,new))
                    for caller in graph:
                        if fn not in graph[caller]:
                            continue
                        if caller in stale:
                            assumed = running[caller]["assumed"].get(fn)
                            if assumed is not None and different(caller, fn, assumed, new):
                                emit("supply_queued_during_rollback", direction="upward", trigger_function=fn,
                                     call_edge=[caller, fn], invalidated_functions=[caller],
                                     reconciliation_round=stale[caller]["reconciliation_round"],
                                     contract_diff=diff(assumed, new))
                            continue
                        active = running.get(caller) or accepted.get(caller)
                        if not active or fn not in active["assumed"]:
                            continue
                        assumed = active["assumed"][fn]
                        if different(caller, fn, assumed, new):
                            invalidate(caller,conflict("upward",fn,caller,assumed,new,"published_contract_changed"))
                # A callee may reject a demand or retain the existing contract.
                for caller, pending in demands.pop(fn,{}).items():
                    if caller in accepted and different(caller, fn, pending["requested_contract"], new):
                        invalidate(caller,conflict("upward",fn,caller,pending["requested_contract"],new,"demand_declined"))
                save_json(private / "contracts.json", {"versions":versions,"contracts":registry})
        finally:
            for control in controls.values():
                control.cancel()
    consistent = all(fn in accepted and all(
        key(contract, signatures)==key(registry[dep], signatures) for dep, contract in accepted[fn]["assumed"].items())
                     for fn in graph) and not demands
    if consistent:
        status = "passed"
    elif time.monotonic()>=deadline:
        status = "timeout"
    overlaps = [{"tasks":[[a["function"],a["attempt"]],[b["function"],b["attempt"]]],
                 "start_s":max(a["start_s"],b["start_s"]), "end_s":min(a["end_s"],b["end_s"])}
                for a,b in combinations(intervals,2) if max(a["start_s"],b["start_s"])<min(a["end_s"],b["end_s"])]
    for overlap in overlaps:
        emit("overlap", **overlap)
    summary = {"case_id":case, "execution_id": execution_id,"status":status,"wall_seconds":elapsed(),"coqchk_passed":consistent,
               "total_tokens":sum(r["total_tokens"] for r in outcomes),
               "token_usage_complete":all(r.get("token_usage_complete",False) for r in outcomes),
               "wasted_vc_exports":sum(r["wasted_vc_exports"] for r in conflicts),
               "wasted_proof_lines":sum(r["wasted_proof_lines"] for r in conflicts),
               "reconciliation_round":len(conflicts),"time_to_first_conflict_s":first,
               "conflicts":conflicts,"overlaps":overlaps,"tasks":intervals,"versions":versions,
               "alpha_equivalent_skipped": len(alpha_skips), "alpha_skips": alpha_skips,
               "cancelled_attempts": sum("cancel_requested_s" in r for r in conflicts),
               "reclaimed_slot_budget_s": sum(r.get("reclaimed_slot_budget_s",0) for r in conflicts),
               "certificates":{fn:r["receipt"] for fn,r in accepted.items()},
               "pending_demands":demands,"attempts":outcomes,"contracts":registry}
    save_json(private / "summary.json",summary)
    emit("case_finished", status=status, coqchk_passed=consistent, total_tokens=summary["total_tokens"])
    return summary
