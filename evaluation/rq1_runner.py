#!/usr/bin/env python3
"""RQ1 specification bug localization runner and scorer (HybridVerifier vs HoarePrompt).

Supports:
  - --dry-run          Validate config, prompts, skills, manifest, and Docker isolation setup.
  - --score <run_dir>  Compute Recall / Precision / FPR broken down by bug category.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import shlex
import sys
from typing import Any

from lib.common import EVAL_ROOT, load_json, resolve_eval_path, save_json
from runtime.run_container import build_docker_command


def validate_rq1_config(cfg: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    manifest_rel = cfg.get("manifest")
    if not manifest_rel or not resolve_eval_path(manifest_rel).exists():
        errors.append(f"Missing manifest: {manifest_rel}")
    for method in cfg.get("methods", []):
        p_rel = cfg.get("prompts", {}).get(method)
        s_rel = cfg.get("skills", {}).get(method)
        if not p_rel or not resolve_eval_path(p_rel).exists():
            errors.append(f"Missing prompt for {method}: {p_rel}")
        if not s_rel or not resolve_eval_path(s_rel).exists():
            errors.append(f"Missing skill for {method}: {s_rel}")
    return errors


def _bug_key(item: dict[str, Any]) -> tuple[str, str]:
    return (
        str(item.get("target_function", "")).strip(),
        str(item.get("clause", "")).strip().lower(),
    )


def score_run(manifest: dict[str, Any], run_dir: Path) -> dict[str, Any]:
    """Score predictions under <run_dir>/<method>/<case_id>.json against groundtruth bugs."""
    summary: dict[str, Any] = {}
    cases_by_id = {c["case_id"]: c for c in manifest.get("cases", [])}

    for method_dir in sorted(p for p in run_dir.iterdir() if p.is_dir() and p.name in {"hybrid", "hoareprompt"}):
        method = method_dir.name
        stats: dict[str, dict[str, int]] = defaultdict(lambda: {"tp": 0, "fp": 0, "fn": 0})

        for case_id, case in cases_by_id.items():
            pred_path = method_dir / f"{case_id}.json"
            preds = load_json(pred_path).get("findings", []) if pred_path.exists() else []
            gt_bugs = case.get("bugs", [])

            gt_map = {_bug_key(b): b.get("category", "unknown") for b in gt_bugs}
            pred_keys = {_bug_key(p): p.get("bug_category", "unknown") for p in preds}

            for k, cat in gt_map.items():
                if k in pred_keys:
                    stats["overall"]["tp"] += 1
                    stats[cat]["tp"] += 1
                else:
                    stats["overall"]["fn"] += 1
                    stats[cat]["fn"] += 1

            for k, cat in pred_keys.items():
                if k not in gt_map:
                    stats["overall"]["fp"] += 1
                    stats[cat]["fp"] += 1

        method_metrics: dict[str, Any] = {}
        for bucket, counts in stats.items():
            tp, fp, fn = counts["tp"], counts["fp"], counts["fn"]
            precision = tp / (tp + fp) if (tp + fp) else 0.0
            recall = tp / (tp + fn) if (tp + fn) else 0.0
            method_metrics[bucket] = {
                **counts,
                "precision": round(precision, 4),
                "recall": round(recall, 4),
            }
        summary[method] = method_metrics
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True, help="Path to rq1_localize.json")
    parser.add_argument("--run-id", default="rq1-preview", help="Run identifier under runs/")
    parser.add_argument("--method", choices=["hybrid", "hoareprompt", "all"], default="all")
    parser.add_argument("--dry-run", action="store_true", help="Validate config and print plan only")
    parser.add_argument("--score", type=Path, help="Score an existing RQ1 run directory")
    args = parser.parse_args()

    cfg_path = args.config.resolve()
    cfg = load_json(cfg_path)
    errors = validate_rq1_config(cfg)
    if errors:
        for err in errors:
            sys.stderr.write(f"[ERROR] {err}\n")
        return 2

    manifest = load_json(resolve_eval_path(cfg["manifest"]))
    if args.score:
        result = score_run(manifest, args.score.resolve())
        print(result)
        return 0

    methods = cfg["methods"] if args.method == "all" else [args.method]
    cases = manifest.get("cases", [])
    container_cfg = cfg.get("container", {})
    print(f"Config OK: {cfg_path.name}")
    agent_cfg = cfg["agent"]
    case_ids = [c["case_id"] for c in cases]
    print(
        f"Model: {agent_cfg['provider']} / {agent_cfg['model']} "
        f"(reasoning={agent_cfg['reasoning']})"
    )
    print(f"Methods: {methods} | Cases ({len(cases)}): {case_ids}")

    if args.dry_run:
        sample_ws = EVAL_ROOT / "runs" / args.run_id / "workspace"
        docker_cmd = build_docker_command(
            image=container_cfg.get("image", "hybridverifier-eval:latest"),
            workspace_dir=sample_ws,
            cpus=container_cfg.get("cpus", 2),
            memory=container_cfg.get("memory", "4g"),
            pids_limit=container_cfg.get("pids_limit", 128),
            tmpfs_size=container_cfg.get("tmpfs_size", "256m"),
            network_mode=container_cfg.get("network_mode", "none"),
            read_only_root=container_cfg.get("read_only_root", True),
            command=["/bin/bash", "-lc", "echo rq1-ready"],
        )
        print("Sample Docker isolation command:")
        print("  " + shlex.join(docker_cmd))
        return 0

    run_dir = EVAL_ROOT / "runs" / args.run_id
    save_json(run_dir / "controller" / "config.snapshot.json", cfg)
    for m in methods:
        (run_dir / m).mkdir(parents=True, exist_ok=True)
    print(
        f"Initialized RQ1 run directory at {run_dir}. "
        "Connect your provider launch adapter before executing live evaluations."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
