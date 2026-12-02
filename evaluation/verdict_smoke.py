"""Run one whole-case writer followed by fresh export and independent coqchk."""
import argparse
import json
from pathlib import Path
import re
import shutil
import time

from create_run import safe_name
from lib.common import EVAL_ROOT, load_json, save_json
from lib.functions import annotations, external_declarations, fixed_interfaces
from lib.live import container
from lib.provider import infer


def c_tokens(source):
    pattern = r"""//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\w+|>>=|<<=|\+\+|--|->|&&|\|\||[<>!=+*/%&|^-]=|<<|>>|[^\s]"""
    return [t for t in re.findall(pattern, source) if not t.startswith(("//", "/*"))]


def checked_candidate(base, writer, target, source):
    shutil.copytree(base, target)
    candidate = writer / source
    if candidate.is_symlink() or not candidate.resolve().is_relative_to(writer):
        raise ValueError("Unsafe source path")
    content = candidate.read_text()
    original = (base / source).read_text()
    if c_tokens(original) != c_tokens(content):
        raise ValueError("Executable tokens changed")
    task = load_json(base / "task.json")
    fixed_interfaces(original, task)
    fixed_interfaces(content, task)
    def attachment(source):
        return [(name, annotations(source[start:end])) for name, start, end in external_declarations(source)]
    if attachment(content) != attachment(original):
        raise ValueError("External contract moved between declarations")
    (target / source).write_text(content)


def run_smoke(run, case):
    from check_run_ready import check_ready, run_lock
    with run_lock(run):
        if not check_ready(run, [case], skip_completed=True):
            return False
        return _run_smoke(run, case)


def _run_smoke(run, case):
    info = load_json(run / "run.json")
    cfg = info["config"]
    src = info["cases"][case]
    model = cfg["worker"]
    private = run / "controller" / case
    private.mkdir(parents=True, exist_ok=False)
    case_dir = run / "cases" / case
    base = case_dir / "workspace"
    writer = case_dir / "writer/workspace"
    shutil.copytree(base, writer)
    tool = run / "controller/formal_case.py"
    shutil.copy2(tool, writer)
    started = time.monotonic()
    deadline = started + model["timeout_seconds"]
    summary = {"case": case, "coqchk_passed": False}
    try:
        with container(run, writer, deadline) as execute:
            def shell(command):
                result = execute(["/bin/bash", "-c", command])
                return result.returncode == 0, result.stdout[-model["tool_output_chars"]:]
            answer, tokens = infer(cfg["account"], model, (run / "controller/smoke.md").read_text(),
                                   private / "agent", timeout=max(.01, deadline-time.monotonic()), shell=shell)
            (private / "agent-answer.md").write_text(answer)
            summary["total_tokens"] = tokens
        checked = case_dir / "audit/workspace"
        checked_candidate(base, writer, checked, src)
        shutil.copy2(tool, checked)
        with container(run, checked, deadline) as execute:
            for action in ("export", "check"):
                result = execute(["python3", "formal_case.py", action])
                (private / f"{action}.log").write_text(result.stdout)
                result.check_returncode()
                if action == "export":
                    proof = (checked / src).parent / "proof"
                    generated = list(proof.glob("*_proof_manual.v"))
                    if not generated or not list(proof.glob("*_goal_check.v")):
                        raise ValueError("Incomplete formal export")
                    for target in generated:
                        submitted = writer / target.relative_to(checked)
                        if submitted.is_symlink() or not submitted.resolve().is_relative_to(writer):
                            raise ValueError("Unsafe proof path")
                        shutil.copyfile(submitted, target)
        receipt = load_json(checked / "receipts/result.json")
        summary["coqchk_passed"] = receipt["status"] == "passed" and bool(receipt["final_interfaces"])
        shutil.copytree(checked / "receipts", private / "independent-coqchk")
    except Exception as exc:
        summary["error"] = str(exc)
    finally:
        summary["wall_seconds"] = time.monotonic()-started
        save_json(private / "summary.json", summary)
        print(json.dumps(summary), flush=True)
    return summary["coqchk_passed"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run-id", required=True)
    p.add_argument("--case", required=True)
    a = p.parse_args()
    raise SystemExit(0 if run_smoke(EVAL_ROOT / "runs" / safe_name(a.run_id), safe_name(a.case)) else 1)
