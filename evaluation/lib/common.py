"""Shared utilities for HybridVerifier evaluation runners."""
from __future__ import annotations

from datetime import datetime, timezone
import json
import os
import uuid
from pathlib import Path
import re
from typing import Any

EVAL_ROOT = Path(__file__).resolve().parent.parent


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def save_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name("." + path.name + "." + uuid.uuid4().hex)
    try:
        with temporary.open("x", encoding="utf-8") as stream:
            if path.is_file():
                os.fchmod(stream.fileno(), path.stat().st_mode & 0o777)
            json.dump(data, stream, indent=2, ensure_ascii=False)
            stream.write("\n")
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def resolve_eval_path(rel_or_abs: str, base: Path = EVAL_ROOT) -> Path:
    p = Path(rel_or_abs)
    return p if p.is_absolute() else (base / p).resolve()


def render_prompt(prompt_path: Path, variables: dict[str, Any]) -> str:
    template = prompt_path.read_text(encoding="utf-8")
    rendered = template
    for key, value in variables.items():
        rendered = rendered.replace("{" + key + "}", str(value))
    return rendered


class EventLogger:
    """Append-only JSONL event logger stored in host-side controller/."""

    def __init__(self, log_path: Path) -> None:
        self.log_path = log_path
        self.log_path.parent.mkdir(parents=True, exist_ok=True)

    def emit(self, event: str, **fields: Any) -> None:
        record = {"ts": utc_now(), "event": event, **fields}
        with self.log_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(record, ensure_ascii=False) + "\n")


_FUNC_DEF_RE = re.compile(
    r"^[a-zA-Z_][\w\s\*]*?\b([a-zA-Z_]\w*)\s*\([^;{}]*\)\s*(?:/\*@[\s\S]*?\*/\s*)?\{",
    re.MULTILINE,
)


def extract_c_call_graph(source_text: str) -> dict[str, list[str]]:
    """Lightweight C call-graph extractor for Verdict prototype planning."""
    no_comments = re.sub(r"/\*[\s\S]*?\*/", " ", source_text)
    no_comments = re.sub(r"//.*", " ", no_comments)
    matches = list(_FUNC_DEF_RE.finditer(no_comments))
    defined = [m.group(1) for m in matches if m.group(1) not in {"if", "while", "for", "switch"}]
    defined_set = set(defined)
    graph: dict[str, list[str]] = {fn: [] for fn in defined}

    for idx, m in enumerate(matches):
        fn = m.group(1)
        if fn not in defined_set:
            continue
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(no_comments)
        body = no_comments[start:end]
        callees = sorted({
            c for c in re.findall(r"\b([a-zA-Z_]\w*)\s*\(", body)
            if c in defined_set and c != fn
        })
        graph[fn] = callees
    return graph
