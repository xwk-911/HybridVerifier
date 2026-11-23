#!/usr/bin/env python3
"""Structured progress logging shared by Hybrid QCP model bridges."""

from __future__ import annotations

from dataclasses import dataclass
import json
import os
import subprocess
import sys
import threading
from typing import Sequence


PREFIX = "QCPLOG\t"


def enabled() -> bool:
    return os.environ.get("QCP_HYBRID_LOG", "").lower() in {"1", "true", "on"}


def emit(call_id: str, kind: str, event: str, text: str = "") -> None:
    if not enabled():
        return
    record = {
        "call_id": call_id,
        "kind": kind,
        "event": event,
        "text": text,
    }
    print(PREFIX + json.dumps(record, ensure_ascii=False), file=sys.stderr, flush=True)


@dataclass
class LoggedResult:
    returncode: int
    stdout: str
    stderr: str


def run_process(
    command: Sequence[str],
    *,
    cwd: str,
    timeout: int,
    kind: str,
    prompt: str,
) -> LoggedResult:
    call_id = f"{kind}-{os.getpid()}"
    emit(call_id, kind, "start", prompt)
    process = subprocess.Popen(
        command,
        cwd=cwd,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        bufsize=1,
    )
    stdout_parts: list[str] = []
    stderr_parts: list[str] = []

    def read_stream(stream: object, parts: list[str], event: str) -> None:
        if stream is None:
            return
        for line in stream:  # type: ignore[union-attr]
            parts.append(line)
            emit(call_id, kind, event, line)

    stdout_thread = threading.Thread(
        target=read_stream, args=(process.stdout, stdout_parts, "delta"), daemon=True
    )
    stderr_thread = threading.Thread(
        target=read_stream, args=(process.stderr, stderr_parts, "runtime"), daemon=True
    )
    stdout_thread.start()
    stderr_thread.start()
    try:
        returncode = process.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()
        stdout_thread.join(timeout=2)
        stderr_thread.join(timeout=2)
        emit(call_id, kind, "error", f"timed out after {timeout}s")
        raise
    stdout_thread.join(timeout=2)
    stderr_thread.join(timeout=2)
    emit(call_id, kind, "end", f"exit {returncode}")
    return LoggedResult(returncode, "".join(stdout_parts), "".join(stderr_parts))
