#!/usr/bin/env python3
"""Compile and independently check the updater quality counterexample.

This is a separate subproject: it is not counted in the core Audit.v module.
The selected core must already have compiled .vo files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parent / "coq")
    parser.add_argument("--workspace", type=Path, default=HERE.parents[1])
    args = parser.parse_args()
    core, workspace = args.core.resolve(), args.workspace.resolve()
    flags = ["-Q", str(core), "HybridQCP", "-Q", str(HERE), "UpdaterQuality"]
    compile_command = ["coqc", *flags, "CapacityCurrentness.v"]
    result = subprocess.run(compile_command, cwd=HERE, capture_output=True, text=True,
                            env={**os.environ, "QCP_WORKSPACE": str(workspace)})
    output = result.stdout + result.stderr
    (HERE / "coqc.log").write_text(output)
    if result.returncode or output.count("Closed under the global context") != 7 or "\nAxioms:" in output:
        raise SystemExit("Counterexample compilation/assumption audit failed; see coqc.log")
    # Use the independent object checker supplied with Coq.
    command = ["coqchk", "-silent", *flags,
               "UpdaterQuality.CapacityCurrentness"]
    checked = subprocess.run(command, cwd=HERE, capture_output=True, text=True)
    (HERE / "coqchk.log").write_text(checked.stdout + checked.stderr)
    if checked.returncode:
        raise SystemExit("Independent coqchk failed; see coqchk.log")
    paths = [HERE / "CapacityCurrentness.v", HERE / "CapacityCurrentness.vo",
             HERE / "check.py", HERE / "coqc.log", HERE / "coqchk.log"]
    # Bind every imported core object and source, including transitive imports.
    paths += sorted(core.glob("*.v")) + sorted(core.glob("*.vo"))
    manifest = {str(p.relative_to(workspace)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in paths}
    (HERE / "receipt.json").write_text(json.dumps({
        "status": "passed", "closed_checks": 7, "coqc_returncode": 0,
        "coqchk_returncode": 0, "compile_command": compile_command,
        "independent_checker_command": command, "sha256": manifest,
        "scope": "Typed logical size/capacity counterexample and WriteCPS oracle-soundness failure. English interpretation and native C layout/realloc correspondence remain external review obligations."
    }, indent=2) + "\n")
    print("PASS: seven closed checks and independent UpdaterQuality.CapacityCurrentness kernel audit")


if __name__ == "__main__":
    main()
