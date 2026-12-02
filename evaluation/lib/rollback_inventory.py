"""Count discarded certified VCs and reconcile export receipts for older runs."""
import hashlib
import json
import re

from lib.common import EventLogger, load_json, save_json


def additional_exports(log):
    """Count direct legacy wrapper invocations with a native success receipt."""
    count = 0
    if log.exists():
        with log.open() as stream:
            for event in map(json.loads, stream):
                item = event.get("params", {}).get("item", {})
                if event.get("method") != "item/completed" or item.get("type") != "dynamicToolCall":
                    continue
                command = item["arguments"]["command"]
                output = "\n".join(block.get("text", "") for block in item.get("contentItems") or [])
                invoked = re.search(r"(?:^|[;&\n])\s*python3\s+(?:\./)?formal_case\.py\s+export\b", command)
                if invoked and "Successfully finished symbolic execution" in output:
                    count += 1
    return count


def inventory(run, case):
    controller = run / "controller"
    summary_path = controller / case / "summary.json"
    summary = load_json(summary_path)
    if summary.get("export_counts_audited"):
        return
    events = controller / "events.jsonl"
    records = []
    with events.open() as stream:
        for row in map(json.loads, stream):
            if row.get("execution_id") != summary.get("execution_id"):
                continue
            if row["event"] != "rollback_accounted" or row["case_id"] != case:
                continue
            fn, idx = row["function"], row["attempt"]
            trial = controller / case / fn / str(idx)
            outcome = load_json(trial / "outcome.json")
            direct = 0
            if "controlled_exports" not in outcome:
                direct = additional_exports(trial / "agent/events.jsonl")
            folder = run / "cases" / case / "attempts" / fn / str(idx)
            goals = list((folder / "audit/rocq/proof").glob("*_goal.v"))
            round_number = row["reconciliation_round"]
            observed = row["wasted_vc_exports"] + direct
            summary["conflicts"][round_number - 1]["wasted_vc_exports"] = observed
            item = {"function": fn, "attempt": idx, "call_edge": row["call_edge"],
                    "direction": row["direction"], "reconciliation_round": round_number,
                    "coqchk_passed": row["coqchk_passed"], "vc_fields": None,
                    "controlled_exports": outcome.get("controlled_exports", outcome["exports"]),
                    "wasted_vc_exports": observed}
            if len(goals) == 1 and row["coqchk_passed"]:
                content = goals[0].read_bytes()
                item.update(vc_fields=len(re.findall(rb"(?m)^Axiom proof_of_\w+\s*:", content)),
                            sha256=hashlib.sha256(content).hexdigest(), path=str(goals[0].relative_to(run)))
            records.append(item)
    logger = EventLogger(events)
    for item in records:
        logger.emit("rollback_inventory", case_id=case, **item)
    summary["discarded_interfaces"] = records
    summary["discarded_certified_vc_fields"] = sum(r["vc_fields"] or 0 for r in records)
    summary["wasted_vc_exports"] = sum(r["wasted_vc_exports"] for r in records)
    summary["export_counts_audited"] = True
    save_json(summary_path, summary)
