# Staged workflow

## Stage 1: internal NL specifications

Keep the top-level and external library contracts fixed. Initially express every task-local helper
Require/Ensure and every loop Inv's semantics in NL, retaining necessary With bindings and
already-justified formal footprints and bounds alongside it. Cover intermediate
boundaries: what inputs and results mean, which resources are owned or transferred, and which
relations survive updates. External functions without bodies are assumed interfaces, not verified
implementations. Ensure describes behavior on return; it does not guarantee termination.

NL must already hold on the path where it is needed. An NL Ensure declared elsewhere does not
activate the updater before that call. If the fixed entry predicate does not yet support a read,
inspect its definition and available unfolding steps, or add a justified local NL obligation.
Do not add `NL("True")` just to enable optimistic execution.

Use the task's supplied source and entrypoint. For the standalone launcher,
run from the directory containing `scripts/` (the repository root):

```bash
python3 scripts/run_symexec.py path/to/case.c --update-mode step -o /tmp/hybrid-attempt-01
```

Follow [running the verifier](running-verifier.md) for updater configuration and
formal export. Submit the first NL candidate with `--update-mode step`. Where
supported, use `--background` and hand the frozen candidate to a read-only reviewer.
Start with source and definition checks, then inspect received feedback and record
its coverage. The writer can formalize reviewed or independently justified
boundaries and use `--update-mode gradual` on the current candidate while NL
remains. Recheck changed boundaries before relying on old findings.
[Execution modes](execution-modes.md) explains the defaults, and
[feedback fields](feedback-fields.md) shows how to inspect the outputs.

Use a fresh output directory for each attempt. Save the candidate C, hashes of headers, definitions,
and strategies, and the matching result and trace. Wait on or poll the same running session.
Timeouts, cancellation, and client disconnection are tool states, not completed semantic feedback.
After an abort, inspect the returned prefix and record the unexecuted suffix.

## Stage 2: helper contracts

For each call group, identify the caller premise that supplies every pure fact and resource in
Require. Check actual arguments, With witnesses, return values, and entry/current bindings.
Resources consumed by Require remain usable only if Ensure returns them or they lie outside the
consumed footprint. Knowing a value does not imply owning its storage cell.

Formalize a call group once its behavior and evidence are understood; unrelated uncovered groups
need not keep every interface in NL. Conversely, one successful execution or a function name alone
is insufficient evidence for advancing an unexamined group.

## Stage 3: invariants and local transformations

Confirm the established interfaces, then translate loop relations and unfold/fold steps.
At each boundary, identify what the next step needs, which definition exposes it, which pure facts
and resources must survive, and how to rebuild the required state before the next call or return.
Review similar sites together, but check each branch's witnesses, ordering, and resources.

## Coverage and completion

Use the same boundary plan to track the stage, attempt, source/context hashes, feedback files,
function/path/loop coverage, issues with evidence, changes, and rerun results. A feedback JSON hash
is not a C source hash. Indexes support navigation; inspect call preconditions, assertions, loop
initialization/preservation/exit, returns, and named-specification derivations.

Merge VC analyses only after checking that their premises, witnesses, paths, and frames match.
Keep unchecked items unknown. The final rerun must use the exact submitted input. Distinguish
execution completion, semantic review, and kernel proof. Even when manual VCs may remain open,
a confirmed invalid VC cannot count as success.
