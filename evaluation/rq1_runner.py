#!/usr/bin/env python3
"""RQ1 specification bug localization runner and scorer (HybridVerifier vs HoarePrompt).

Supports:
  - --dry-run          Validate config, prompts, skills, manifest, and Docker isolation setup.
  - --score <run_dir>  Compute Recall / Precision / FPR broken down by bug category.
"""
from __future__ import annotations

import argparse
import json
from create_run import create, safe_name
from lib.rq1_live import evaluate
from collections import defaultdict
from pathlib import Path
import shlex
import sys
from typing import Any

from lib.common import EVAL_ROOT, load_json, resolve_eval_path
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

        for bucket in ("overall", "memory_ownership", "pure_logic"):
            stats[bucket] = {"tp": 0, "fp": 0, "fn": 0}
        negative_counts = defaultdict(int)
        false_alarm_counts = defaultdict(int)
        negatives = false_alarms = 0
        for case_id, case in cases_by_id.items():
            pred_path = method_dir / f"{case_id}.json"
            if not pred_path.is_file():
                raise ValueError(f"Missing prediction: {pred_path}")
            preds = load_json(pred_path)["findings"]
            gt_bugs = case.get("bugs", [])

            if not gt_bugs:
                negatives += 1
                false_alarms += int(bool(preds))
            for cat in ("memory_ownership", "pure_logic"):
                if not any(b["category"] == cat for b in gt_bugs):
                    negative_counts[cat] += 1
                    false_alarm_counts[cat] += int(any(p["bug_category"] == cat for p in preds))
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
        for cat in ("memory_ownership", "pure_logic"):
            count = negative_counts[cat]
            method_metrics.setdefault(cat, {}).update(negative_cases=count, false_alarms=false_alarm_counts[cat],
                                                     fpr=false_alarm_counts[cat] / count if count else None)
        method_metrics["negative_cases"] = {"count": negatives, "false_alarms": false_alarms,
                                            "fpr": false_alarms / negatives if negatives else None}
        summary[method] = method_metrics
    if not summary:
        raise ValueError("No predictions found to score")
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, help="RQ1 config (optional for scoring a frozen run)")
    parser.add_argument("--run-id", default="rq1-preview", help="Run identifier under runs/")
    parser.add_argument("--method", choices=["hybrid", "hoareprompt", "all"], default="all")
    parser.add_argument("--dry-run", action="store_true", help="Validate config and print plan only")
    parser.add_argument("--case", action="append", help="Select case IDs from the manifest")
    parser.add_argument("--score", type=Path, help="Score an existing RQ1 run directory")
    args = parser.parse_args()

    if args.score and (args.score / "controller/manifest.json").is_file():
        print(json.dumps(score_run(load_json(args.score / "controller/manifest.json"), args.score), indent=2))
        return 0
    if args.config is None:
        parser.error("--config is required for launching or scoring a legacy run")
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
        print(json.dumps(result, indent=2))
        return 0

    methods = cfg["methods"] if args.method == "all" else [args.method]
    cases = manifest.get("cases", [])
    if args.case:
        cases = [c for c in cases if c["case_id"] in args.case]
        if len(cases) != len(set(args.case)):
            parser.error("Unknown case ID")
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
            **container_cfg,
            workspace_dir=sample_ws,
            command=["/bin/bash", "-lc", "echo rq1-ready"],
        )
        print("Sample Docker isolation command:")
        print("  " + shlex.join(docker_cmd))
        return 0

    run_dir = EVAL_ROOT / "runs" / safe_name(args.run_id)
    if not run_dir.exists():
        create(cfg_path, args.run_id, case_ids)
    frozen = load_json(run_dir / "run.json")
    if args.case and set(case_ids) - frozen["cases"].keys():
        parser.error("Case absent from frozen run")
    for case in args.case or frozen["cases"]:
        for method in methods:
            evaluate(run_dir, method, case)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
