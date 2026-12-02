"""Host-only codex-personal RPC. Model threads have no host execution environment."""
from contextlib import nullcontext
import json
import os
from pathlib import Path
import signal
import subprocess
from threading import Timer
import time


def infer(account, model, prompt, log_dir, *, timeout, schema=None, shell=None, control=None):
    if model["provider"] != "codex-personal":
        raise ValueError("Unsupported provider")
    if control:
        control.check()
    log_dir.mkdir(mode=0o700, parents=True, exist_ok=False)
    env = {**os.environ, "CODEX_PERSONAL_HOME": account["auth_home"],
           "CODEX_PERSONAL_HTTP_PROXY": account["http_proxy"],
           "CODEX_PERSONAL_HTTPS_PROXY": account["http_proxy"],
           "CODEX_PERSONAL_ALL_PROXY": account["all_proxy"]}
    cmd = ["codex-personal", "--no-daemon", "--disable", "apps", "--disable", "plugins",
           "--disable", "multi_agent", "--disable", "hooks", "--enable", "skip_host_skill_discovery",
           "-c", "web_search=\"disabled\"", "-c", "mcp_servers={}", "app-server", "--stdio"]
    started = time.monotonic()
    with (log_dir / "stderr.log").open("w") as err, (log_dir / "events.jsonl").open("w") as log:
        proc = subprocess.Popen(cmd, cwd=log_dir, env=env, text=True, stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=err, start_new_session=True)

        def stop():
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

        def send(message):
            proc.stdin.write(json.dumps(message) + "\n")
            proc.stdin.flush()

        def receive():
            line = proc.stdout.readline()
            if not line:
                if time.monotonic() - started >= timeout:
                    raise TimeoutError("Model deadline exceeded")
                raise RuntimeError(f"Model RPC closed; see {log_dir}")
            log.write(line)
            log.flush()
            return json.loads(line)

        def request(number, method, params):
            send({"id": number, "method": method, "params": params})
            while True:
                msg = receive()
                if msg.get("id") == number and "method" not in msg:
                    if "error" in msg:
                        raise RuntimeError(msg["error"])
                    return msg["result"]

        timer = Timer(timeout, stop)
        def run_turn():
            request(1, "initialize", {"clientInfo": {"name": "hybrid_eval", "version": "1"},
                                      "capabilities": {"experimentalApi": True}})
            send({"method": "initialized"})
            settings = {"model": model["model"], "ephemeral": True, "allowProviderModelFallback": False,
                        "approvalPolicy": "never", "sandbox": "read-only", "environments": []}
            if shell:
                settings["dynamicTools"] = [{"type": "function", "name": "container_shell",
                    "description": "Run a shell command in the isolated task container in /workspace.",
                    "inputSchema": {"type": "object", "properties": {"command": {"type": "string"}},
                                    "required": ["command"], "additionalProperties": False}}]
            thread = request(2, "thread/start", settings)
            if thread["model"] != model["model"]:
                raise RuntimeError("Provider selected a different model")
            turn = {"threadId": thread["thread"]["id"], "effort": model["reasoning"],
                    "input": [{"type": "text", "text": prompt}]}
            if schema:
                turn["outputSchema"] = schema
            request(3, "turn/start", turn)
            answer, tokens = "", None
            while True:
                msg = receive()
                method = msg.get("method")
                params = msg.get("params", {})
                if "id" in msg:
                    if method == "item/tool/call" and shell and params["tool"] == "container_shell":
                        ok, out = shell(params["arguments"]["command"])
                        send({"id": msg["id"], "result": {"success": ok, "contentItems": [
                            {"type": "inputText", "text": out}]}})
                    else:
                        send({"id": msg["id"], "error": {"code": -32601, "message": "Unavailable"}})
                elif method == "item/completed" and params["item"]["type"] == "agentMessage":
                    answer = params["item"]["text"]
                elif method == "thread/tokenUsage/updated":
                    tokens = params["tokenUsage"]["total"]["totalTokens"]
                elif method == "turn/completed":
                    if params["turn"]["status"] != "completed" or not answer:
                        raise RuntimeError(params["turn"])
                    return answer, tokens

        resource = control.resource(proc.pid, stop) if control else nullcontext()
        timer.start()
        try:
            with resource:
                return run_turn()
        finally:
            timer.cancel()
            stop()
            proc.wait()
            proc.stdout.close()
            try:
                proc.stdin.close()
            except BrokenPipeError:
                pass

