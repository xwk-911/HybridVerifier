"""Freeze a selection of public tasks and a run-local Docker launcher."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from lib.common import EVAL_ROOT, load_json, resolve_eval_path, save_json, utc_now


def safe_name(value):
    if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", value):
        raise ValueError(f"Invalid run or case name {value!r}")
    return value


def create(config, run_id, ids):
    cfg = load_json(config)
    manifest = load_json(resolve_eval_path(cfg["manifest"]))
    cases = {case["case_id"]: case for case in manifest["cases"]}
    selected = list(dict.fromkeys(ids or cases))
    if not selected or set(selected) - cases.keys():
        raise ValueError("Empty selection or unknown case")
    runs = EVAL_ROOT / "runs"
    runs.mkdir(exist_ok=True)
    dest = runs / safe_name(run_id)
    if dest.exists():
        raise FileExistsError(dest)
    with tempfile.TemporaryDirectory(dir=runs) as temp:
        root = Path(temp) / "run"
        private = root / "controller"
        private.mkdir(parents=True, mode=0o700)
        cfg["container"]["image"] = subprocess.check_output(
            ["docker", "image", "inspect", "--format", "{{.Id}}", cfg["container"]["image"]], text=True).strip()
        digest = cfg["container"]["image"].removeprefix("sha256:")
        receipt = EVAL_ROOT / "runtime/experiment-frozen" / digest / "inputs.json"
        if receipt.is_file():
            shutil.copy2(receipt, private / "image-inputs.json")
        if cfg["container"]["network_mode"] != "none" or not cfg["container"]["read_only_root"]:
            raise ValueError("Runs require isolated networking and a read-only container root")
        info = {"run_id": run_id, "created": utc_now(), "config": cfg, "cases": {}, "inputs": {}}
        for case_id in selected:
            safe_name(case_id)
            case = cases[case_id]
            source = resolve_eval_path(case["source_file"])
            public = next(p for p in source.parents if p.name == case_id)
            if public.parent.parent != EVAL_ROOT / "dataset" or any(
                    p.is_symlink() or p.name == "groundtruth" for p in public.rglob("*")):
                raise ValueError(f"Unexpected public tree: {public}")
            ws = root / "cases" / case_id / "workspace"
            shutil.copytree(public, ws)
            installed = {}
            for role in ("worker", "aligner"):
                if cfg.get(role, {}).get("skill"):
                    skill = resolve_eval_path(cfg[role]["skill"])
                    directory = ws / ".agents/skills" / skill.parent.name
                    if directory in installed and installed[directory] != skill.parent:
                        raise ValueError("Conflicting skill directories: " + str(directory))
                    if directory not in installed:
                        shutil.copytree(skill.parent, directory)
                        installed[directory] = skill.parent
            if case_id in cfg.get("reference_support", {}):
                shutil.copytree(resolve_eval_path(cfg["reference_support"][case_id]),
                                private / "reference-support" / case_id)
            if case_id in cfg.get("coq_preludes", {}):
                (ws / "compiler-prelude.v").write_text("\n".join(cfg["coq_preludes"][case_id]) + "\n")
            info["cases"][case_id] = str(source.relative_to(public))
            for f in ws.rglob("*"):
                if f.is_file():
                    info["inputs"][str(f.relative_to(root))] = hashlib.sha256(f.read_bytes()).hexdigest()
        for section in ("prompts", "skills"):
            for role, rel in cfg.get(section, {}).items():
                shutil.copy2(resolve_eval_path(rel), private / f"{section}-{role}.md")
        if cfg.get("worker", {}).get("assumption_prompt"):
            shutil.copy2(resolve_eval_path(cfg["worker"]["assumption_prompt"]), private / "assumptions.md")
        if "smoke" in cfg:
            shutil.copy2(resolve_eval_path(cfg["smoke"]["prompt"]), private / "smoke.md")
        if cfg.get("worker"):
            shutil.copy2(EVAL_ROOT / "runtime/formal_case.py", private / "formal_case.py")
        for role in ("worker", "aligner"):
            for key in ("prompt", "skill"):
                if cfg.get(role, {}).get(key):
                    shutil.copy2(resolve_eval_path(cfg[role][key]), private / f"{key}-{role}.md")
        save_json(private / "manifest.json", {"cases": [cases[k] for k in selected]})
        save_json(root / "run.json", info)
        shutil.copy2(EVAL_ROOT / "runtime/run_container.py", root / "container.py")
        os.rename(root, dest)
    print(dest, flush=True)
    return dest


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--config", type=Path, required=True)
    p.add_argument("--run-id", required=True)
    p.add_argument("--case", action="append")
    a = p.parse_args()
    create(a.config, a.run_id, a.case)
