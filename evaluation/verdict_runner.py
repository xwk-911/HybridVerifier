#!/usr/bin/env python3
"""Verdict prototype evaluation runner (RQ2 & RQ3).

Supports three modes via independent JSON configs:
  - verdict_formal       (N formal workers, 0 align workers)
  - verdict_hybrid       (N-1 formal workers + 1 HybridVerifier aligner)
  - verdict_hoareprompt  (N-1 formal workers + 1 HoarePrompt aligner)

Use --dry-run to validate configs, prompts, skills, concurrency budgets,
and Docker commands without launching any LLM or container runs.
"""
from __future__ import annotations

import argparse
import errno
import math
import subprocess
import signal
import uuid
from pathlib import Path
import shlex
import sys
from typing import Any

from lib.common import (
    EVAL_ROOT,
    load_json,
    resolve_eval_path,
)
from check_run_ready import check_ready, run_lock
from create_run import create, safe_name
from lib.verdict_schedule import run_case
from lib.rollback_inventory import inventory
from runtime.run_container import build_docker_command


def validate_verdict_config(cfg: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    conc = cfg.get("concurrency", {})
    total = int(conc.get("total_worker_slots", 0))
    formal = int(conc.get("formal_worker_slots", 0))
    align = int(conc.get("align_worker_slots", 0))
    if total <= 0 or formal + align != total:
        errors.append(
            f"Invalid concurrency split: total={total}, formal={formal}, align={align}"
        )

    for action in ("export_seconds", "check_seconds", "bash_seconds"):
        value = cfg.get("tool_timeouts", {}).get(action)
        if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
            errors.append(f"Invalid tool_timeouts.{action}")
    mode = cfg.get("mode")
    if mode not in {"verdict_formal", "verdict_hybrid", "verdict_hoareprompt"}:
        errors.append(f"Unsupported mode: {mode}")
    if mode == "verdict_formal" and align != 0:
        errors.append("verdict_formal must have align_worker_slots == 0")
    if mode in {"verdict_hybrid", "verdict_hoareprompt"} and align != 1:
        errors.append(f"{mode} expects align_worker_slots == 1 (got {align})")

    for label, rel in [
        ("manifest", cfg.get("manifest")),
        ("worker.prompt", cfg.get("worker", {}).get("prompt")),
        ("worker.skill", cfg.get("worker", {}).get("skill")),
    ]:
        if not rel or not resolve_eval_path(rel).exists():
            errors.append(f"Missing {label}: {rel}")

    if align > 0:
        aligner = cfg.get("aligner", {})
        for label, rel in [
            ("aligner.prompt", aligner.get("prompt")),
            ("aligner.skill", aligner.get("skill")),
        ]:
            if not rel or not resolve_eval_path(rel).exists():
                errors.append(f"Missing {label}: {rel}")

    return errors


def completed(run, case):
    try:
        return has_certificates(run, case)
    except (OSError, KeyError, ValueError):
        return False


def has_certificates(run, case):
    path = run / "controller" / case / "summary.json"
    if not path.exists():
        return False
    summary = load_json(path)
    certificates = summary.get("certificates", {})
    if not summary.get("coqchk_passed") or not certificates or set(certificates) != set(summary["versions"]):
        return False
    for receipt in certificates.values():
        path = run / receipt
        if not path.resolve().is_relative_to(run / "cases" / case) or not path.is_file():
            return False
        data = load_json(path)
        if data.get("status") != "passed" or not data.get("final_interfaces"):
            return False
    return True


def archive_attempts(run, case):
    private = run / "controller" / case
    work = run / "cases" / case / "attempts"
    if private.exists() or work.exists():
        archive = run / "controller/history" / case / uuid.uuid4().hex
        archive.mkdir(parents=True)
        if private.exists():
            private.rename(archive / "controller")
        if work.exists():
            work.rename(archive / "attempts")


def reap(run):
    from lib.live import remove_container
    names = subprocess.check_output(["docker", "ps", "-aq", "--filter", "label=hv.eval.run=" + run.name], text=True)
    for identifier in names.split():
        remove_container(identifier)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True, help="Path to verdict_*.json config")
    parser.add_argument("--run-id", default="dry-run-preview", help="Run identifier under runs/")
    parser.add_argument("--case", action="append", help="Optional single case_id filter")
    parser.add_argument("--skip-completed", action="store_true", help="Reuse passed cases with kernel receipts")
    parser.add_argument("--screen", action="store_true", help="Use the config screen_cases subset")
    parser.add_argument("--dry-run", action="store_true", help="Validate setup and print execution plan only")
    args = parser.parse_args()

    cfg_path = args.config.resolve()
    cfg = load_json(cfg_path)
    if args.screen:
        if args.case or not cfg.get("screen_cases"):
            parser.error("--screen requires config screen_cases and no --case overrides")
        args.case = cfg["screen_cases"]
    errors = validate_verdict_config(cfg)
    if errors:
        for err in errors:
            sys.stderr.write(f"[ERROR] {err}\n")
        return 2

    manifest = load_json(resolve_eval_path(cfg["manifest"]))
    cases = manifest.get("cases", [])
    if args.case:
        by_id = {case["case_id"]: case for case in cases}
        missing = set(args.case) - by_id.keys()
        if missing:
            parser.error(f"Unknown cases: {sorted(missing)}")
        cases = [by_id[name] for name in dict.fromkeys(args.case)]

    container_cfg = cfg.get("container", {})
    conc = cfg["concurrency"]
    worker_cfg = cfg["worker"]
    case_ids = [c["case_id"] for c in cases]
    print(f"Config OK: {cfg_path.name} (mode={cfg['mode']})")
    print(
        f"Model: {worker_cfg['provider']} / {worker_cfg['model']} "
        f"(reasoning={worker_cfg['reasoning']})"
    )
    print(
        f"Concurrency budget N={conc['total_worker_slots']} "
        f"(formal={conc['formal_worker_slots']}, align={conc['align_worker_slots']}, "
        f"align_backend={cfg.get('align_backend', 'none')})"
    )
    print(f"Selected cases ({len(cases)}): {case_ids}")

    if args.dry_run:
        sample_ws = EVAL_ROOT / "runs" / args.run_id / "cases" / (cases[0]["case_id"] if cases else "sample") / "workspace"
        docker_cmd = build_docker_command(
            **container_cfg,
            workspace_dir=sample_ws,
            command=["/bin/bash", "-lc", "echo ready"],
        )
        print("Sample Docker isolation command:")
        print("  " + shlex.join(docker_cmd))
        return 0

    if cfg["mode"] != "verdict_formal":
        parser.error("Live alignment backend is not configured")
    run_dir = EVAL_ROOT / "runs" / safe_name(args.run_id)
    if not run_dir.exists():
        try:
            create(cfg_path, args.run_id, case_ids)
        except OSError as exc:
            if exc.errno not in {errno.EEXIST, errno.ENOTEMPTY} or not (run_dir / "run.json").is_file():
                raise
    frozen = load_json(run_dir / "run.json")
    if frozen["config"].get("mode") != cfg["mode"]:
        parser.error("Frozen mode does not match selected configuration")
    selected = case_ids if args.case else list(frozen["cases"])
    if set(selected) - frozen["cases"].keys():
        parser.error("Case absent from frozen run")
    with run_lock(run_dir):
        reap(run_dir)
        if not check_ready(run_dir, selected, skip_completed=True):
            return 2
        passed = True
        try:
            for case in selected:
                if args.skip_completed and completed(run_dir, case):
                    print(case, "previously passed", flush=True)
                    continue
                archive_attempts(run_dir, case)
                result = run_case(run_dir, case)
                inventory(run_dir, case)
                print(case, result["status"], result["reconciliation_round"], flush=True)
                passed &= result["coqchk_passed"]
        finally:
            reap(run_dir)
    return 0 if passed else 1


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, interrupted)
    raise SystemExit(main())
