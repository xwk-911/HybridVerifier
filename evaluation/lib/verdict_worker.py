"""One per-function speculative attempt in a private container and an independent audit."""
import json
from pathlib import Path
import re
import shutil
import time

from lib.common import load_json, render_prompt, save_json
from lib.functions import contracts, key, parse, predicate_types, replace_contracts
from lib.live import container
from lib.provider import infer
from verdict_smoke import checked_candidate


def proof_lines(ws):
    count = 0
    for path in ws.glob("rocq/proof/*_proof_manual.v"):
        if path.is_symlink() or not path.resolve().is_relative_to(ws):
            continue
        text = re.sub(r"\(\*[\s\S]*?\*\)", "", path.read_text())
        for body in re.findall(r"\bProof\.(.*?)(?:\b(?:Qed|Defined|Admitted|Abort)\.|\Z)", text, re.S):
            count += sum(bool(line.strip()) and line.strip() != "admit." for line in body.splitlines())
    return count


def usage(log):
    total = None
    if log.exists():
        with log.open() as stream:
            for line in stream:
                try:
                    msg = json.loads(line)
                except json.JSONDecodeError:
                    # A cancelled RPC can close stdout halfway through its final record.
                    continue
                if msg.get("method") == "thread/tokenUsage/updated":
                    total = msg["params"]["tokenUsage"]["total"]["totalTokens"]
    return total


def attempt(run, case, name, index, graph, snapshot, versions, demands, deadline, announce, previous, control):
    info = load_json(run / "run.json")
    cfg = info["config"]
    model = cfg["worker"]
    private = run / "controller" / case / name / str(index)
    public = run / "cases" / case
    base = public / "workspace"
    attempt_dir = public / "attempts" / name / str(index)
    ws = attempt_dir / "workspace"
    src = info["cases"][case]
    private.mkdir(parents=True)
    shutil.copytree(base, ws)
    shutil.copy2(run / "controller/formal_case.py", ws)
    assumed = {k: snapshot[k] for k in graph[name]}
    state = {"function": name, "attempt": index, "assumed": assumed, "versions": versions,
             "exports": 0, "proof_lines": 0, "coqchk_passed": False, "demand": None}
    task = load_json(base / "task.json")
    try:
        control.check()
        source = (base / src).read_text()
        signatures = predicate_types(source)
        readonly = []
        if index > 1:
            prior = public / "attempts" / name / str(index-1) / "workspace"
            for proof in sorted(prior.glob("rocq/proof/*_proof_manual.v")):
                if proof.is_symlink() or not proof.resolve().is_relative_to(prior):
                    continue
                ref = ws / ("previous_attempt_manual.v" if not readonly else "previous_" + proof.name)
                shutil.copyfile(proof, ref)
                ref.chmod(0o444)
                readonly.append((ref, "/workspace/" + ref.name))
        skill_path = Path(".agents/skills") / Path(model["skill"]).parent.name / "SKILL.md"
        skill = (base / skill_path).read_text()
        limits = cfg["tool_timeouts"]
        unknown = [k for k in assumed if not assumed[k]]
        if unknown:
            schema = {"type": "object", "required": unknown, "additionalProperties": False,
                      "properties": {k: {"type": "string"} for k in unknown}}
            prompt = render_prompt(run / "controller/assumptions.md",
                                   {"function_name": name, "callees": ", ".join(unknown), "source": source})
            answer, _ = infer(cfg["account"], model, prompt, private / "assumption-agent", schema=schema, control=control,
                              timeout=max(.01, deadline-time.monotonic()))
            provisional = json.loads(answer)
            if set(provisional) != set(unknown) or any(
                    not re.fullmatch(r"/\*@(?:(?!\*/)[\s\S])*?\*/", v.strip()) or
                    not all(k in v for k in ("Require","Ensure")) for v in provisional.values()):
                raise ValueError("Invalid provisional contract")
            assumed.update(provisional)
        announce(name, index, dict(assumed))
        supplied = {k: v for k, v in snapshot.items() if v}
        (ws / src).write_text(replace_contracts(source, {**supplied, **assumed}))
        save_json(ws / "contracts.json", {"assumed": assumed, "versions": versions, "demands": demands,
                                          "last_cycle": previous})
        prompt = render_prompt(run / "controller/prompt-worker.md", {
            "function_name": name, "source_file": src, "skill_path": str(skill_path), "skill_content": skill, "callees": graph[name],
            "callers": [f for f in graph if name in graph[f]], "case_id": case,
            "entry_function": task["entry_functions"], "contract_registry_path": "contracts.json",
            "contract_version": versions[name], "conflict_output_path": "conflict.json"})
        with container(run, ws, deadline, control=control, readonly=readonly) as execute:
            def shell(command):
                if command in ("export", "check"):
                    action = command
                    result = execute(["python3", "formal_case.py", action, "--function", name], limits[action + "_seconds"])
                    if action == "export" and result.returncode == 0:
                        state["exports"] += 1
                    with (private / (action + ".log")).open("a") as log:
                        log.write(result.stdout)
                else:
                    result = execute(["bash", "-c", command], limits["bash_seconds"])
                return result.returncode == 0, result.stdout[-model["tool_output_chars"]:]
            answer, _ = infer(cfg["account"], model, prompt, private / "agent",
                              timeout=max(.01, deadline-time.monotonic()), shell=shell, control=control)
            (private / "answer.md").write_text(answer)
        audit = attempt_dir / "audit"
        checked_candidate(base, ws, audit, src)
        proposed = contracts((audit / src).read_text())
        conflict = ws / "conflict.json"
        demand = None
        if conflict.is_file() and not conflict.is_symlink():
            demand = load_json(conflict)
            if (demand.get("callee") not in assumed or demand.get("clause") not in ("Require", "Ensure")
                    or not demand.get("evidence") or not demand.get("requested_contract")
                    or key(demand["requested_contract"], signatures) != key(proposed[demand["callee"]], signatures)
                    or key(demand["requested_contract"], signatures) == key(assumed[demand["callee"]], signatures)):
                raise ValueError("Demand must identify a changed direct callee interface and a failing obligation")
        for callee, value in assumed.items():
            if demand and callee == demand["callee"]:
                continue
            if key(proposed[callee], signatures) != key(value, signatures):
                raise ValueError("Unreported change to assumed callee " + callee)
        if not proposed[name]:
            raise ValueError("No formal function contract submitted")
        # Check the owner body in the common public translation-unit context. Private
        # imports or edits elsewhere in the writer's file cannot affect the certificate.
        candidate = (audit / src).read_text()
        function = parse(candidate)[name]
        shared = replace_contracts(source, {**supplied, **assumed, name: proposed[name]})
        if demand:
            shared = replace_contracts(shared, {demand["callee"]: demand["requested_contract"]})
        span = parse(shared)[name]
        (audit / src).write_text(shared[:span.body] + candidate[function.body:function.end] + shared[span.end:])
        shutil.copy2(run / "controller/formal_case.py", audit)
        with container(run, audit, deadline, control=control) as execute:
            result = execute(["python3", "formal_case.py", "export", "--function", name], limits["export_seconds"])
            (private / "independent-export.log").write_text(result.stdout)
            result.check_returncode()
            if f"End of function `{name}`" not in result.stdout.splitlines():
                raise ValueError("Native export did not finish the assigned function")
            manual, = (audit / src).parent.glob("proof/*_proof_manual.v")
            submitted = ws / manual.relative_to(audit)
            if submitted.is_symlink() or not submitted.resolve().is_relative_to(ws):
                raise ValueError("Unsafe manual proof")
            shutil.copyfile(submitted, manual)
            result = execute(["python3", "formal_case.py", "check"], limits["check_seconds"])
            (private / "independent-check.log").write_text(result.stdout)
            result.check_returncode()
        receipt = load_json(audit / "receipts/result.json")
        if receipt["status"] != "passed" or not receipt["final_interfaces"]:
            raise ValueError("Missing independent kernel certificate")
        state.update(coqchk_passed=True, contract=proposed[name], demand=demand,
                     receipt=str((audit / "receipts/result.json").relative_to(run)))
    except Exception as exc:
        state["error"] = str(exc)
    finally:
        state["cancelled"] = control.event.is_set()
        state["controlled_exports"] = state["exports"]
        journal = ws / "formal-exports.jsonl"
        if journal.is_file() and not journal.is_symlink():
            records = []
            for line in journal.read_text().splitlines():
                try:
                    records.append(json.loads(line))
                except json.JSONDecodeError:
                    state["export_journal_complete"] = False
            state["exports"] = max(state["exports"], sum(bool(row["files"]) for row in records))
        state["proof_lines"] = proof_lines(ws)
        totals = [usage(p) for p in private.glob("*/events.jsonl")]
        state["total_tokens"] = sum(v for v in totals if v is not None)
        state["token_usage_complete"] = not state["cancelled"] and bool(totals) and None not in totals
        save_json(private / "outcome.json", state)
    return state
