#!/usr/bin/env python3
"""Isolated Docker container launcher for HybridVerifier evaluation tasks."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys


def build_docker_command(
    *,
    image: str,
    workspace_dir: Path,
    reports_dir: Path | None = None,
    socket_path: Path | None = None,
    readonly_mounts: list[tuple[Path, str]] | None = None,
    env: dict[str, str] | None = None,
    cpus: int | float = 2,
    memory: str = "4g",
    pids_limit: int = 128,
    tmpfs_size: str = "256m",
    network_mode: str = "none",
    read_only_root: bool = True,
    interactive: bool = False,
    command: list[str] | None = None,
) -> list[str]:
    for src in [workspace_dir, reports_dir, *(p for p, _ in readonly_mounts or [])]:
        if src and (set(src.resolve().parts) & {"controller", "groundtruth"} or
                    any(p.name in {"controller", "groundtruth"} for p in src.glob("*"))):
            raise ValueError(f"Refusing mount of private data: {src}")
    cmd: list[str] = [
        "docker", "run", "--rm", "--pull=never",
        "--network", network_mode,
        "--cap-drop", "ALL",
        "--security-opt", "no-new-privileges",
        "--pids-limit", str(pids_limit),
        "--tmpfs", f"/tmp:rw,nosuid,nodev,size={tmpfs_size}",
        "--user", f"{os.getuid()}:{os.getgid()}",
        "--cpus", str(cpus),
        "--memory", str(memory),
        "--workdir", "/workspace",
        "-v", f"{workspace_dir.resolve()}:/workspace:rw",
    ]
    if read_only_root:
        cmd.append("--read-only")
    if reports_dir is not None:
        cmd += ["-v", f"{reports_dir.resolve()}:/reports:rw"]
    if socket_path is not None:
        cmd += [
            "-v", f"{socket_path.resolve()}:/run/eval-controller.sock:rw",
            "-e", "EVAL_CONTROLLER_SOCKET=/run/eval-controller.sock",
        ]
    for src, dst in (readonly_mounts or []):
        cmd += ["-v", f"{src.resolve()}:{dst}:ro"]
    for k, v in (env or {}).items():
        cmd += ["-e", f"{k}={v}"]
    if interactive:
        cmd.append("-it")
    cmd.append(image)
    cmd.extend(command or ["/bin/bash"])
    return cmd


def main() -> int:
    frozen = Path(__file__).resolve().parent / "run.json"
    if frozen.is_file():
        parser = argparse.ArgumentParser(description="Open an isolated, frozen public workspace")
        parser.add_argument("--case", required=True)
        parser.add_argument("command", nargs=argparse.REMAINDER)
        args = parser.parse_args()
        meta = json.loads(frozen.read_text())
        if args.case not in meta["cases"]:
            parser.error("Case absent from frozen run")
        workspace = frozen.parent / "cases" / args.case / "workspace"
        command = args.command[1:] if args.command[:1] == ["--"] else args.command
        return subprocess.call(build_docker_command(**meta["config"]["container"], workspace_dir=workspace,
            interactive=not command and sys.stdin.isatty(), command=command))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, help="Evaluation JSON config file")
    parser.add_argument("--image", help="Override Docker image")
    parser.add_argument("--workspace", type=Path, required=True, help="Task workspace dir")
    parser.add_argument("--reports", type=Path, help="Optional reports dir mounted at /reports")
    parser.add_argument("--socket", type=Path, help="Optional host controller Unix socket")
    parser.add_argument("--network", help="Override network mode (default from config or none)")
    parser.add_argument("--print-command", action="store_true", help="Print docker command only")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()

    container_cfg = {}
    if args.config:
        cfg = json.loads(args.config.read_text(encoding="utf-8"))
        container_cfg = cfg.get("container", {})

    image = args.image or container_cfg.get("image", "hybridverifier-eval:latest")
    network_mode = args.network or container_cfg.get("network_mode", "none")
    inner_cmd = args.command[1:] if args.command[:1] == ["--"] else args.command
    interactive = not inner_cmd and sys.stdin.isatty() and sys.stdout.isatty()

    docker_cmd = build_docker_command(
        image=image,
        workspace_dir=args.workspace,
        reports_dir=args.reports,
        socket_path=args.socket,
        cpus=container_cfg.get("cpus", 2),
        memory=container_cfg.get("memory", "4g"),
        pids_limit=container_cfg.get("pids_limit", 128),
        tmpfs_size=container_cfg.get("tmpfs_size", "256m"),
        network_mode=network_mode,
        read_only_root=container_cfg.get("read_only_root", True),
        interactive=interactive,
        command=inner_cmd or ["/bin/bash"],
    )
    if args.print_command:
        print(shlex.join(docker_cmd))
        return 0
    return subprocess.call(docker_cmd)


if __name__ == "__main__":
    raise SystemExit(main())
