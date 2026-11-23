# Run the verifier and collect feedback

Commands below run from the directory containing `scripts/` and `.agents/`
(the repository root). Run the commands from this repository root.
An evaluation workspace may supply its own scripts with the same names; use that
workspace's entrypoint and configured source. Replace `input.c` in examples with
the actual task source.

## First analysis

Use the prebuilt `linux-binary/symexec`. `--symexec-bin FILE` selects another binary.
Install the Rocq libraries as described in the root README.

If the binary or updater setup is missing, complete these preparation steps
before the mixed quick-start command in the skill.

For mixed execution, reuse an existing `updater.json`. If none exists, copy
`updater.example.json` to `updater.json` and configure its `command` array and
`timeout_seconds`. The array selects the executable, model and arguments. The
launcher does not load `.env` or infer a provider from inherited command variables.
Missing mixed configuration is an error.

```bash
python3 scripts/run_symexec.py input.c --update-mode step \
  -o /tmp/hybrid-attempt-01 --debug-json
```

The default batch discovers function bodies and schedules them with adaptive
resource and updater limits. Infrastructure retries are bounded and share the
invocation deadline; they do not prove a failed VC. Read `adaptive-scheduling.json`,
the batch result and each function's artifacts. `--function-jobs` remains an
explicit diagnostic override; evaluation uses automatic scheduling.
Use a fresh output directory per candidate. Pass native include/strategy options
after `--`; run `--help` for supported wrapper options.

For overlapping review and formalization, freeze the source and its definitions in a
separate workspace and run the hybrid command there as a background process. Use
separate outputs for the current formal candidate. The reviewer reads only the
frozen inputs and their feedback; reconcile findings before the final proof check.
Use the shell to manage background processes.

For analysis without model services:

```bash
python3 scripts/run_symexec.py input.c --update-mode gradual \
  -o /tmp/hybrid-gradual-01 --debug-json
```

This forgets current NL after transitions and leaves NL-dependent VCs open.
It does not prove the mixed run. See [execution modes](execution-modes.md).

## Updater command configuration

The bridge writes instructions and the transition prompt to stdin and expects
one NL patch JSON object on stdout. It runs the command in an empty temporary
directory. Use absolute paths or `{config_dir}` for configuration-relative files.
For commands that print progress on stdout, put `{response_file}` in their output
argument; the bridge then reads that file and fails if it is missing.
`{schema_file}` supplies a per-request JSON Schema. Use the supplied example for
the full CLI invocation; do not infer correctness from a configured model name.

`--updater-config FILE` explicitly selects another configuration.

## Read the result

The batch's `result.json` points to per-function outputs. Each function has
`result.json`, `execution.txt` and updater records; `--debug-json` also writes
`result.full.json` with NL update journals and complete prompts. `--record-points`
adds `states.jsonl`. Use [feedback fields](feedback-fields.md) to index these
artifacts and inspect the raw VCs and matching trace.

Checker is off by default, so compact JSON normally omits verification verdicts.
The specification writer reviews the exported VCs. A zero exit code means the
tool completed its operation; it does not close open VCs or verify callee bodies.
In mixed boundary mode, the updater can request closure of a recorded arrival.
Execution emits a hybrid VC from the frozen arrival to `False` and continues
with the other arrivals. Read the `branch-closure` obligations in the debug
output before accepting coverage. Formal Coq export re-executes the fully formal
source and retains its usual proof requirements.
Updater/schema failures and timeouts are tool failures, not semantic evidence.
Do not switch a failed mixed run to gradual and report it as mixed success.

When requested, `run_symexec.py --checker-command COMMAND` enables the external
checker hook for that invocation. Point queries keep it off; gradual rejects
explicit activation and suppresses inherited checker services.

## Formal export and proof checking

Once the candidate is formal, export traditional Coq VCs separately:

```bash
python3 scripts/run_symexec.py input.c --coq --whole-program -o /tmp/formal-export
python3 scripts/check_coq.py CASE_COQ_DIR --coq-project PATH_TO_CoqProject
```

Replace both uppercase paths with the actual case directory and `_CoqProject`
file. Omit updater,
checker and update-mode options for formal export; it uses no model services and
rejects NL or nonempty optimistic heaps. Proof checking compiles the selected
proofs and checks final modules with `coqchk`; it does not rerun C. Regenerate VCs
after changing C, headers, definitions or strategies. Prove the manual VCs and
preserve the generated auto file as QCP's trusted automatic part. Follow
[translation checks](translation-checks.md) for proof inventory and final interfaces.

If formal export stalls near a loop, inspect the last recorded state. Where an
invariant can replace accumulated path facts, use `Inv Assert` with the needed
bounds, entry identities and storage, then recheck the affected VCs.

Allow time for a clean proof build and kernel check. Require a passing result
from `check_coq.py` before reporting verification success.

Before starting that build, compare the latest exported interface with the
installed final wrapper: every required manual field must be included under its
exact exported name. A compiled lemma in a worker's file does not supply a
missing wrapper alias. Include new fields introduced by local annotation
bridges, and ensure all case modules are present before the final export.
Check that the wrapper imports the generated goal module when it uses
unqualified VC names. Compile the assembled wrapper locally before the clean check.
This interface review catches installation omissions; it is not a proof check
and does not replace the clean build or its input-binding checks.

For a particular source location or optional reuse, read [point queries](point-queries.md).
