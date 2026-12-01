#!/usr/bin/env python3
"""Container-side verification client.

When EVAL_CONTROLLER_SOCKET is set, forwards verification requests to the
host-side controller so credentials/updater endpoints remain outside the
container. Otherwise invokes HybridVerifier locally inside the container.
"""
import json
import os
from pathlib import Path
import socket
import subprocess
import sys


def submit_to_controller(sock_path: str, argv: list[str]) -> int:
    payload = json.dumps({"argv": argv, "cwd": os.getcwd()}).encode("utf-8") + b"\n"
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
        conn.connect(sock_path)
        conn.sendall(payload)
        conn.shutdown(socket.SHUT_WR)
        chunks: list[bytes] = []
        while True:
            data = conn.recv(65536)
            if not data:
                break
            chunks.append(data)
    reply = json.loads(b"".join(chunks).decode("utf-8"))
    if reply.get("stdout"):
        sys.stdout.write(reply["stdout"])
    if reply.get("stderr"):
        sys.stderr.write(reply["stderr"])
    return int(reply.get("exit_code", 1))


def main() -> int:
    sock_path = os.environ.get("EVAL_CONTROLLER_SOCKET")
    if sock_path and Path(sock_path).exists():
        return submit_to_controller(sock_path, sys.argv[1:])

    hv_root = Path(os.environ.get("HYBRIDVERIFIER_ROOT", "/opt/hybridverifier"))
    script = hv_root / "scripts" / "run_symexec.py"
    if not script.exists():
        sys.stderr.write(f"verification_client: missing {script}\n")
        return 2
    return subprocess.call([sys.executable, str(script), *sys.argv[1:]])


if __name__ == "__main__":
    raise SystemExit(main())
