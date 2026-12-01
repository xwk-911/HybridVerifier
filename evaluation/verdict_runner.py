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
from pathlib import Path
import shlex
import sys
from typing import Any

from lib.common import (
    EVAL_ROOT,
    EventLogger,
    extract_c_call_graph,
    load_json,
    resolve_eval_path,
    save_json,
    utc_now,
)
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


def init_case_layout(run_dir: Path, case_id: str, cfg: dict[str, Any]) -> dict[str, Path]:
    case_dir = run_dir / "cases" / case_id
    workspace_dir = case_dir / "workspace"
    artifacts_dir = case_dir / "artifacts"
    controller_dir = run_dir / "controller" / case_id
    for d in (workspace_dir, artifacts_dir, controller_dir):
        d.mkdir(parents=True, exist_ok=True)
    registry_path = controller_dir / "contracts.json"
    if not registry_path.exists():
        save_json(
            registry_path,
            {
                "case_id": case_id,
                "version": 0,
                "created_at": utc_now(),
                "mode": cfg["mode"],
                "functions": {},
                "revisions": [],
            },
        )
    return {
        "case_dir": case_dir,
        "workspace": workspace_dir,
        "artifacts": artifacts_dir,
        "controller": controller_dir,
        "registry": registry_path,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True, help="Path to verdict_*.json config")
    parser.add_argument("--run-id", default="dry-run-preview", help="Run identifier under runs/")
    parser.add_argument("--case", help="Optional single case_id filter")
    parser.add_argument("--dry-run", action="store_true", help="Validate setup and print execution plan only")
    args = parser.parse_args()

    cfg_path = args.config.resolve()
    cfg = load_json(cfg_path)
    errors = validate_verdict_config(cfg)
    if errors:
        for err in errors:
            sys.stderr.write(f"[ERROR] {err}\n")
        return 2

    manifest = load_json(resolve_eval_path(cfg["manifest"]))
    cases = manifest.get("cases", [])
    if args.case:
        cases = [c for c in cases if c.get("case_id") == args.case]
        if not cases:
            sys.stderr.write(f"[ERROR] Case not found in manifest: {args.case}\n")
            return 2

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
            image=container_cfg.get("image", "hybridverifier-eval:latest"),
            workspace_dir=sample_ws,
            cpus=container_cfg.get("cpus", 2),
            memory=container_cfg.get("memory", "4g"),
            pids_limit=container_cfg.get("pids_limit", 128),
            tmpfs_size=container_cfg.get("tmpfs_size", "256m"),
            network_mode=container_cfg.get("network_mode", "none"),
            read_only_root=container_cfg.get("read_only_root", True),
            command=["/bin/bash", "-lc", "echo ready"],
        )
        print("Sample Docker isolation command:")
        print("  " + shlex.join(docker_cmd))
        return 0

    run_dir = EVAL_ROOT / "runs" / args.run_id
    save_json(run_dir / "controller" / "config.snapshot.json", cfg)
    logger = EventLogger(run_dir / "controller" / "events.jsonl")
    logger.emit("run_initialized", run_id=args.run_id, mode=cfg["mode"], cases=[c["case_id"] for c in cases])

    for case in cases:
        case_id = case["case_id"]
        paths = init_case_layout(run_dir, case_id, cfg)
        src_path = resolve_eval_path(case["source_file"])
        call_graph = extract_c_call_graph(src_path.read_text(encoding="utf-8")) if src_path.exists() else {}
        save_json(paths["controller"] / "call_graph.json", call_graph)
        logger.emit("case_prepared", case_id=case_id, source_exists=src_path.exists(), functions=list(call_graph.keys()))

    print(
        f"Initialized run directory at {run_dir}. "
        "Connect your provider launch adapter in verdict_runner.py before starting live runs."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
