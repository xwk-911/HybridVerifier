"""Run agent tools in a bounded, credential-free case container."""
from contextlib import contextmanager
import importlib.util
import json
import os
from pathlib import Path
import socketserver
import subprocess
import tempfile
import threading
import time
import uuid

from lib.common import load_json, save_json
from lib.provider import infer


class AttemptControl:
    """Register each live resource, including resources acquired during cancellation."""
    def __init__(self):
        self.event = threading.Event()
        self.lock = threading.Lock()
        self.active = {}

    def check(self):
        if self.event.is_set():
            raise InterruptedError("Attempt cancelled")

    @contextmanager
    def resource(self, identifier, stop):
        with self.lock:
            cancelled = self.event.is_set()
            if not cancelled:
                self.active[identifier] = stop
        if cancelled:
            stop()
            self.check()
        try:
            yield
        finally:
            with self.lock:
                self.active.pop(identifier, None)

    def cancel(self):
        with self.lock:
            self.event.set()
            resources = list(self.active.items())
        # Close the host RPC first, even when the tool call is blocked in Docker.
        errors = []
        for _, stop in reversed(resources):
            try:
                stop()
            except (OSError, subprocess.SubprocessError) as exc:
                errors.append(str(exc))
        if errors:
            raise RuntimeError("Error cancelling resources: " + ", ".join(errors))


def remove_container(name):
    # The deadline, invalidation callback and context exit can all observe the
    # same container while Docker is asynchronously removing its --rm rootfs.
    deadline = time.monotonic() + 30
    while True:
        proc = subprocess.run(["docker", "rm", "-f", name], capture_output=True, text=True,
                              timeout=max(.01, deadline-time.monotonic()))
        if not proc.returncode or "no such container" in proc.stderr.lower():
            return
        if "removal" not in proc.stderr.lower() or "in progress" not in proc.stderr.lower():
            raise RuntimeError(f"Removing {name}: {proc.stderr.strip()}")
        if time.monotonic() >= deadline:
            raise TimeoutError(f"Container removal did not finish: {name}")
        time.sleep(.05)


@contextmanager
def container(run, workspace, deadline, socket_path=None, *, control=None, readonly=None):
    config = load_json(run / "run.json")["config"]
    if not workspace.resolve().is_relative_to((run / "cases").resolve()):
        raise ValueError("Workspace must be a run case")
    spec = importlib.util.spec_from_file_location("frozen_container", run / "container.py")
    launcher = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(launcher)
    control = control or AttemptControl()
    control.check()
    name = "hv-eval-" + uuid.uuid4().hex
    cmd = launcher.build_docker_command(**config["container"], workspace_dir=workspace, socket_path=socket_path,
        readonly_mounts=readonly, env={"HOME": "/tmp", "TMPDIR": "/tmp"}, command=["sleep", str(max(.01, deadline-time.monotonic()))])
    cmd[2:2] = ["--name", name, "--label", "hv.eval.run=" + run.name, "-d"]

    def remaining():
        seconds = deadline-time.monotonic()
        if seconds <= 0:
            raise TimeoutError("Attempt deadline exceeded")
        return seconds

    try:
        subprocess.run(cmd, check=True, capture_output=True, timeout=remaining())
        with control.resource(name, lambda: remove_container(name)):
            def execute(argv, seconds=None):
                control.check()
                limit = remaining()
                if seconds is not None:
                    limit = min(seconds, limit)
                # Kill the command process group inside the container on expiration.
                started = time.monotonic()
                result = subprocess.run(["docker", "exec", name, "timeout", "-s", "KILL", str(limit), *argv],
                                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        errors="replace", timeout=limit+2)
                control.check()
                if result.returncode in (124,137) and time.monotonic()-started >= limit:
                    result.stdout += f"\nCommand exceeded the {limit:.2f}s limit.\n"
                return result
            yield execute
    finally:
        remove_container(name)


@contextmanager
def updater(cfg, ws, private, deadline):
    model = cfg["updater"]
    save_json(ws / "updater.json", {
        "command": ["python3", "/opt/evaluation/verification_client.py", "{schema_file}", "{response_file}"],
        "transport": "prompt-stdio", "max_input_chars": model["max_input_chars"],
        "timeout_seconds": model["timeout_seconds"],
        "identity": {k: model[k] for k in ("provider", "model", "reasoning")}})
    class Request(socketserver.StreamRequestHandler):
        def handle(self):
            try:
                payload = json.loads(self.rfile.readline(model["max_input_chars"] * 8))
                prompt = payload["prompt"]
                if not isinstance(prompt, str) or len(prompt) > model["max_input_chars"]:
                    raise ValueError("Invalid updater prompt")
                answer, _ = infer(cfg["account"], model, prompt, private / ("update-" + uuid.uuid4().hex),
                                  schema=payload["schema"],
                                  timeout=min(model["timeout_seconds"], max(.01, deadline-time.monotonic())))
                reply = {"answer": answer}
            except Exception as exc:
                reply = {"error": str(exc)}
            self.wfile.write(json.dumps(reply).encode())
    # Unix socket path length is limited. Only its inode is mounted in Docker.
    with tempfile.TemporaryDirectory(prefix="hv-") as tmp:
        sock = Path(tmp) / "updater.sock"
        with socketserver.UnixStreamServer(str(sock), Request) as server:
            os.chmod(sock, 0o600)
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                yield sock
            finally:
                server.shutdown()
                thread.join()
