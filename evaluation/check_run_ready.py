"""Admit a frozen selection before opening any model session."""
import argparse
from contextlib import contextmanager
import fcntl
import hashlib
from pathlib import Path
import shutil
import sys
import tempfile
import time

from create_run import safe_name
from lib.common import EVAL_ROOT, load_json, save_json
from lib.functions import fixed_interfaces, parse
from lib.live import container


@contextmanager
def run_lock(run):
    with (run / "controller/run.lock").open("a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise RuntimeError(f"Run already active: {run.name}") from exc
        yield


def check_case(run, row, info, logs):
    case = row["case_id"]
    case_dir = run / "cases" / case
    base = case_dir / "workspace"
    task = load_json(base / "task.json")
    frozen = {p: value for p, value in info["inputs"].items()
              if Path(p).is_relative_to(base.relative_to(run))}
    actual = {str(p.relative_to(run)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in base.rglob("*") if p.is_file() and not p.is_symlink()}
    if frozen != actual or any(p.is_symlink() for p in base.rglob("*")):
        raise ValueError("Frozen public inputs changed")
    fixed_interfaces((base / task["source"]).read_text(), task)
    limits = info["config"]["tool_timeouts"]
    status = {"static": "passed", "public_compile": "pending", "reference": row["reference_proof_status"]}
    save_json(logs / "checks.json", status)

    def tool(ws, action, stem=None):
        args = ["python3", "formal_case.py", action]
        if stem:
            args.extend(["--reference-stem", stem])
        limit = limits["export_seconds" if action == "export" else "check_seconds"]
        if stem and action == "check":
            limit = info["config"]["preflight"]["reference_check_seconds"]
            args.extend(["--check-seconds", str(limit)])
        with container(run, ws, time.monotonic() + limit + 10) as execute:
            result = execute(args, limit)
        label = ("reference-" if stem else "public-") + action
        (logs / (label + ".log")).write_text(result.stdout)
        if (ws / "receipts").is_dir():
            shutil.copytree(ws / "receipts", logs / label, dirs_exist_ok=True)
        if result.returncode:
            raise ValueError(f"{label} exited {result.returncode}: {result.stdout[-600:]}")
        return result.stdout

    # Each temp directory is mounted alone and destroyed before admitting a worker.
    with tempfile.TemporaryDirectory(dir=case_dir) as tmp:
        ws = Path(tmp) / "public"
        shutil.copytree(base, ws)
        shutil.copy2(run / "controller/formal_case.py", ws)
        tool(ws, "compile-public")
    status["public_compile"] = "passed"
    save_json(logs / "checks.json", status)
    if status["reference"] == "pending":
        return {**status, "reference": "skipped_upstream_pending"}
    if status["reference"] != "complete":
        raise ValueError("Unknown reference proof status")
    ref = EVAL_ROOT / row["groundtruth_dir"] / "rocq"
    if ref.resolve().parent.parent != (EVAL_ROOT / "groundtruth/verdict").resolve():
        raise ValueError("Unexpected reference location")
    with tempfile.TemporaryDirectory(dir=case_dir) as tmp:
        ws = Path(tmp) / "reference-check"
        shutil.copytree(base, ws)
        shutil.copytree(ref, ws / "rocq", dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("*.vo", "*.vos", "*.vok", "*.glob", "*.aux"))
        shutil.copy2(run / "controller/formal_case.py", ws)
        task["reference_external_predicates"] = info["config"]["preflight"]["external_predicates"].get(case, {})
        task["source"] = "rocq/solution_annotated.c"
        save_json(ws / "task.json", task)
        proof = ws / "rocq/groundtruth"
        manual, = proof.glob("*_proof_manual.v")
        stem = manual.name.removesuffix("_proof_manual.v")
        goal = proof / (stem + "_goal.v")
        goal.unlink()  # The certificate must type-check against freshly exported obligations.
        support = run / "controller/reference-support" / case
        if support.is_dir():
            shutil.copytree(support, ws / "reference-support")
            tool(ws, "compile-public", stem)
        exported = tool(ws, "export", stem)
        missing = [fn for fn in parse((ws / task["source"]).read_text())
                   if f"End of function `{fn}`" not in exported.splitlines()]
        if missing or not goal.is_file():
            raise ValueError(f"Incomplete reference export: missing functions {missing}")
        tool(ws, "check", stem)
        receipt = load_json(ws / "receipts/result.json")
        if receipt["status"] != "passed" or not receipt["final_interfaces"]:
            raise ValueError("No kernel certificate for reference")
    return {**status, "reference": "export_and_coqchk_passed"}


def input_fingerprint(run, row):
    digest = hashlib.sha256()
    case = row["case_id"]
    inputs = [run / "run.json", run / "container.py", run / "controller/formal_case.py",
              run / "controller/manifest.json", Path(__file__), run / "cases" / case / "workspace",
              run / "controller/reference-support" / case]
    if row["reference_proof_status"] == "complete":
        inputs.append(EVAL_ROOT / row["groundtruth_dir"] / "rocq")
    for root in inputs:
        for path in sorted(root.rglob("*") if root.is_dir() else [root]):
            if path.is_symlink():
                raise ValueError("Unexpected link in qualification inputs: " + str(path))
            if path.is_file():
                digest.update(str(path).encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def check_ready(run, selected, *, skip_completed=False):
    info = load_json(run / "run.json")
    rows = {r["case_id"]: r for r in load_json(run / "controller/manifest.json")["cases"]}
    if not selected or set(selected) - rows.keys():
        raise ValueError("Selection must contain only cases in the frozen manifest")
    results = {}
    for case in selected:
        logs = run / "controller/readiness" / case
        logs.mkdir(parents=True, exist_ok=True)
        cache = logs / "admission.json"
        try:
            fingerprint = input_fingerprint(run, rows[case])
            previous = load_json(cache) if skip_completed and cache.is_file() else {}
            if previous.get("ready") and previous.get("fingerprint") == fingerprint:
                results[case] = previous
            else:
                save_json(cache, {"ready": False, "fingerprint": fingerprint, "status": "checking"})
                save_json(logs / "checks.json", {"static": "pending", "public_compile": "pending"})
                results[case] = {**check_case(run, rows[case], info, logs),
                                 "ready": True, "fingerprint": fingerprint}
                save_json(cache, results[case])
        except Exception as exc:
            partial = load_json(logs / "checks.json") if (logs / "checks.json").exists() else {}
            results[case] = {**partial, "ready": False, "error": str(exc)}
            save_json(cache, results[case])
        print(case, results[case], flush=True)
    save_json(run / "controller/readiness.json", results)
    return bool(results) and all(r["ready"] for r in results.values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--case", action="append")
    parser.add_argument("--skip-completed", action="store_true")
    args = parser.parse_args()
    run = EVAL_ROOT / "runs" / safe_name(args.run_id)
    with run_lock(run):
        sys.exit(0 if check_ready(run, args.case or list(load_json(run / "run.json")["cases"]), skip_completed=args.skip_completed) else 1)
