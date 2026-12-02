import json
from pathlib import Path
import shutil
import time
from contextlib import nullcontext

import jsonschema

from lib.common import load_json, render_prompt, save_json
from lib.live import container, updater
from lib.provider import infer


def object_schema(fields):
    return {"type": "object", "properties": fields, "additionalProperties": False, "required": list(fields)}


def evaluate(run, method, case):
    info = load_json(run / "run.json")
    cfg = info["config"]
    model = cfg["agent"]
    src = info["cases"][case]
    private = run / "controller" / case / method
    private.mkdir(parents=True)
    original = run / "cases" / case / "workspace"
    ws = original.parent / method / "workspace"
    shutil.copytree(original, ws)
    started = time.monotonic()
    deadline = started + model["timeout_seconds"]
    prompt = render_prompt(run / "controller" / f"prompts-{method}.md",
                           {"source_file": src, "case_id": case, "output_path": "final response"})
    prompt += "\n" + (run / "controller" / f"skills-{method}.md").read_text()
    findings = object_schema({"target_function": {"type": "string"}, "clause": {"enum": ["Require","Ensure","Inv"]},
                             "bug_category": {"enum": ["memory_ownership","pure_logic"]},
                             "evidence": {"type": "string"}, "suggested_fix": {"type": "string"}})
    schema = object_schema({"case_id": {"enum": [case]}, "method": {"enum": [method]},
                            "findings": {"type": "array", "items": findings}})
    bridge = updater(cfg, ws, private, deadline) if method == "hybrid" else nullcontext(None)
    with bridge as sock, container(run, ws, deadline, sock) as execute:
        source = execute(["cat", src])
        source.check_returncode()
        prompt += "\n" + source.stdout
        if method == "hybrid":
            opts = cfg["symexec"]
            argv = ["HybridVerifier", src, "--debug-json", "--record-points", "-o", "/workspace/trace",
                    "--updater-config", "/workspace/updater.json", "--deadline", str(opts["timeout_seconds"])]
            for key in ("update_mode","update_policy","pending_mode","branch_jobs","path_updater_jobs"):
                argv += ["--" + key.replace("_", "-"), str(opts[key])]
            proc = execute(argv)
            (private / "symexec.log").write_text(proc.stdout)
            result = ws / "trace/result.json"
            if not result.is_file():
                raise RuntimeError(f"No execution trace. See {private}/symexec.log")
            trace = load_json(result)
            shutil.move(str(result.parent), private / "trace")
            functions = trace.get("functions", [])
            failures = []
            for row in functions:
                if row["exit_code"] == 0:
                    continue
                detail = (row.get("result") or {}).get("errormessage") or {}
                message = detail.get("Main Error Message", "")
                if not message or any(term in message.lower() for term in ("updater", "timeout", "deadline")):
                    failures.append(row["name"] + ": " + message)
            if not functions or failures:
                raise RuntimeError(f"Incomplete HybridVerifier evidence: {failures}. See {private}/trace")
            prompt += "\nHybridVerifier result.json\n" + json.dumps(trace)
        for header in sorted(original.rglob("*.h")):
            prompt += f"\n{header.name}\n" + header.read_text()
        answer, tokens = infer(cfg["account"], model, prompt, private / "agent", schema=schema,
                               timeout=max(.01, deadline-time.monotonic()))
        data = json.loads(answer)
        jsonschema.validate(data, schema)
        save_json(run / method / (case + ".json"), data)
        save_json(private / "summary.json", {"total_tokens": tokens, "wall_seconds": time.monotonic()-started})
