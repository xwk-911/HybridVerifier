"""Build the experiment from an allowlisted, offline Docker context."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

from lib.common import EVAL_ROOT, load_json, save_json


def build():
    cfg = load_json(EVAL_ROOT / "configs/build.json")
    root = EVAL_ROOT.parent
    runtime = EVAL_ROOT / "runtime"
    staging = runtime / "experiment-frozen"
    staging.mkdir(exist_ok=True)
    base_id = subprocess.check_output(["docker", "image", "inspect", "--format", "{{.Id}}",
                                       cfg["base_image"]], text=True).strip()
    vendor, = (Path.home() / ".local/lib/node_modules/@openai/codex").glob(
        "**/x86_64-unknown-linux-musl/bin/codex")
    with tempfile.TemporaryDirectory(dir=staging) as tmp:
        ctx = Path(tmp)
        hv = ctx / "hybridverifier"
        hv.mkdir()
        for name in ("linux-binary", "Rocq", "scripts"):
            shutil.copytree(root / name, hv / name, ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
        shutil.copy2(root / "_CoqProject", hv)
        shutil.copytree(EVAL_ROOT / "skills", ctx / "skills")
        for filename in ("verification_client.py", "hybrid_updater_limit.py"):
            shutil.copy2(runtime / filename, ctx)
        shutil.copy2(runtime / "Experiment.Dockerfile", ctx / "Dockerfile")
        shutil.copytree(runtime / "public", ctx / "public")
        shutil.copy2(root / "examples/common.strategies", ctx / "public")
        agent = ctx / "agent"
        agent.mkdir()
        for name in ("codex", "codex-code-mode-host"):
            shutil.copy2(vendor.with_name(name), agent)
        shutil.copy2(shutil.which("rg"), agent / "rg")
        inputs = {}
        for path in sorted(ctx.rglob("*")):
            if path.is_file():
                with path.open("rb") as stream:
                    inputs[str(path.relative_to(ctx))] = hashlib.file_digest(stream, "sha256").hexdigest()
        command = ["docker", "build", "--pull=false", "--network=none", "--build-arg",
                   "BASE_IMAGE=" + cfg["base_image"], "--build-arg", f"JOBS={cfg['library_jobs']}",
                   "--iidfile", str(staging / "image.id"), "-t", cfg["image"], str(ctx)]
        with (staging / "build.log").open("w") as log:
            subprocess.run(command, check=True, stdout=log, stderr=subprocess.STDOUT)
        image_id = (staging / "image.id").read_text().strip()
        save_json(staging / "inputs.json", {"image": image_id, "base": base_id,
                                           "settings": cfg, "files": inputs})
        receipt = staging / image_id.partition(":")[2]
        receipt.mkdir(exist_ok=True)
        for filename in ("inputs.json", "build.log", "image.id"):
            shutil.copy2(staging / filename, receipt)
        shutil.copy2(ctx / "Dockerfile", receipt)
        print(image_id, len(inputs), "inputs")


if __name__ == "__main__":
    build()
