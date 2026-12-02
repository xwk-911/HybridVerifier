#!/usr/bin/env python3
"""Forward only a model prompt and its response schema to the host updater."""
import json
import os
from pathlib import Path
import socket
import sys


def main():
    schema, answer = map(Path, sys.argv[1:])
    payload = {"schema": json.loads(schema.read_text()), "prompt": sys.stdin.read()}
    with socket.socket(socket.AF_UNIX) as conn:
        conn.connect(os.environ["EVAL_CONTROLLER_SOCKET"])
        conn.sendall(json.dumps(payload).encode() + b"\n")
        conn.shutdown(socket.SHUT_WR)
        with conn.makefile("rb") as stream:
            reply = json.load(stream)
    if "error" in reply:
        raise RuntimeError(reply["error"])
    answer.write_text(reply["answer"])


if __name__ == "__main__":
    main()
