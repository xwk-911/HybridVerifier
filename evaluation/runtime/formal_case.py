"""Export fresh formal interfaces and check them with the installed Rocq kernel."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import sys

HV = Path("/opt/hybridverifier")
WS = Path("/workspace")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["export", "check", "compile-public"])
    parser.add_argument("--function")
    parser.add_argument("--reference-stem")
    parser.add_argument("--check-seconds", type=int)
    args = parser.parse_args()
    task = json.loads((WS / "task.json").read_text())
    src = WS / task["source"]
    folder = src.parent
    out = folder / ("groundtruth" if args.reference_stem else "proof")
    out.mkdir(exist_ok=True)
    logic = "PVbench." + task["case"].replace("/", ".")
    flags = []
    for line in (HV / "_CoqProject").read_text().splitlines():
        kind, path, module = shlex.split(line)
        if path.startswith("Rocq/"):
            flags.extend([kind, str(HV / path), module])
    flags.extend(["-R", str(WS), logic])
    support = WS / "reference-support"
    if support.exists():
        flags.extend(["-Q", str(support), "SimpleC.EE.QCP_demos_LLM"])
    project = WS / "_CoqProject"
    project.write_text(shlex.join(flags) + "\n")
    prelude = WS / "compiler-prelude.v"
    prelude_flags = ["-load-vernac-source", str(prelude)] if prelude.is_file() else []
    if args.action == "compile-public":
        public = [WS / p for p in task["public_definitions"]]
        if support.exists():
            public += sorted(support.glob("*.v"))
        order = shlex.split(subprocess.check_output(["coqdep", *flags, "-sort", *public], text=True))
        ordered = [Path(p).resolve() for p in order if Path(p).resolve() in public]
        if set(public) != set(ordered) or folder / "spec_lib.v" not in public:
            raise ValueError("Incomplete public module set")
        for path in ordered:
            subprocess.run(["coqc", *prelude_flags, *flags, str(path)], check=True)
        return 0
    if args.action == "check":
        argv = [sys.executable, str(HV / "scripts/check_coq.py"), str(folder),
                "--coq-project", str(project), "-o", "receipts"]
        if args.check_seconds:
            argv.extend(["--timeout-seconds", str(args.check_seconds)])
        if args.reference_stem and task.get("reference_external_predicates"):
            # Upstream's abstract data interface may use Parameter. Compile its
            # immutable dependency modules in full and kernel-check every one.
            sys.path.insert(0, str(HV / "scripts"))
            from check_coq import unproved_commands
            libs = sorted(folder.glob("*.v"))
            order = shlex.split(subprocess.check_output(["coqdep", *flags, "-sort", *libs], text=True))
            for lib in (Path(p) for p in order if Path(p) in libs):
                text = lib.read_text()
                for declaration in task["reference_external_predicates"].get(str(lib.relative_to(WS)), []):
                    if text.splitlines().count(declaration) != 1:
                        raise ValueError("Reference external interface changed")
                    text = text.replace(declaration, "")
                if unproved_commands(text):
                    raise ValueError("Unproved reference dependency: " + lib.name)
                subprocess.run(["coqc", *prelude_flags, *flags, str(lib)], check=True)
            modules = [arg for p in libs for arg in ("-norec", logic + ".rocq." + p.stem)]
            subprocess.run(["coqchk", "-silent", *flags, *modules], check=True)
            argv[2] = str(out)
        if not prelude.is_file():
            return subprocess.call(argv)
        # coqdep and coqchk keep their normal flags. A frozen public prelude
        # brings the input's notation module into scope for coqc only.
        with tempfile.TemporaryDirectory(dir=WS) as tmp:
            wrapper = Path(tmp) / "coqc"
            wrapper.write_text("#!/bin/sh\nexec " + shlex.join([shutil.which("coqc"),
                "-load-vernac-source", str(prelude)]) + ' "$@"\n')
            wrapper.chmod(0o755)
            return subprocess.call(argv, env={**os.environ, "PATH": tmp + ":" + os.environ["PATH"]})
    cmd = [str(HV / "linux-binary/symexec"), "-I" + str(folder) + "/",
           "-I/workspace/public/headers/", "-I/opt/evaluation/include/",
           "-slp", "/opt/evaluation/include/", "SimpleC.EE.QCP_demos_LLM",
           "-slp", str(folder) + "/", "SimpleC.EE.QCP_demos_LLM",
           "--input-file=" + str(src), "--coq-output-dir=" + str(out) + "/",
           "--coq-logic-path=" + logic + ".rocq.proof", "--no-exec-info"]
    if args.reference_stem:
        # Export under the logical names imported by the supplied manual proofs.
        stem = args.reference_stem
        cmd = [arg for arg in cmd if not arg.startswith(("--coq-output-dir=", "--coq-logic-path="))]
        cmd.extend(["--coq-logic-path=" + logic + ".rocq.groundtruth",
                    "--goal-file=" + str(out / (stem + "_goal.v")),
                    "--proof-auto-file=" + str(WS / (stem + "_proof_auto.v")),
                    "--proof-manual-file=" + str(WS / (stem + "_proof_manual.v"))])
        if support.exists():
            cmd.extend(["-I" + str(support) + "/", "-slp", str(support) + "/", "SimpleC.EE.QCP_demos_LLM"])
    if args.function:
        cmd += ["--function=" + args.function]
    result = subprocess.run(cmd)
    if result.returncode == 0:
        with (WS / "formal-exports.jsonl").open("a") as log:
            log.write(json.dumps({"function": args.function, "files": sorted(p.name for p in out.glob("*_goal.v"))}) + "\n")
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())
