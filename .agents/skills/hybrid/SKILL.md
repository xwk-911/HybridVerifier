---
name: hybrid
description: Write and diagnose QCP natural-language or mixed specifications using verifier VCs and execution traces. Gradually formalize helper contracts, then loop invariants, while preserving the supplied top-level contract.
---

# Write and check hybrid specifications

Preserve the supplied C implementation, top-level contract and mathematical
definitions. Added helpers must not reinterpret the top-level requirements.
Execution completion makes feedback available; open VCs and uncovered code
still need review.

When Coq proving is required, prove only manual VCs and their supporting lemmas.
Leave `*_proof_auto.v` unchanged; auto VCs require no proof.

## Start an analysis

Run from the directory containing `scripts/` and `.agents/` (the repository root), or use the task's supplied workspace entrypoint:

```bash
python3 scripts/run_symexec.py input.c --update-mode step -o /tmp/hybrid-attempt-01 --debug-json
```

Reuse the configured updater. Mode decides whether NL is updated; policy decides
when. `--update-mode step` selects mixed execution; `gradual` makes no
updater/checker calls and forgets live NL at transitions. `--update-policy`
separately chooses scheduling: launchers and new evaluation runs default to
`boundary`, batching paths at semantic boundaries. A supplied run configuration
controls its own policy. Resource PendingFrame defaults to off;
`--pending-mode on` enables conditional frame restoration with proof debt.
Checker is off by default: the writer reviews exported VCs.

After an interrupted mixed run, repeat its command with `--resume` and the same
`-o` directory to reuse validated updater replies and request only unfinished
updates. Keep the source, definitions and model settings unchanged. Native C
execution rebuilds its state; a model reply interrupted before validation is retried.
Managed runs require a supporting runtime and `updater.checkpoint_resume=true`.

Read [running the verifier](references/running-verifier.md) for setup, artifacts,
formal export and `scripts/check_coq.py`; read
[execution modes](references/execution-modes.md) when choosing a mode or policy.
For source-location queries and optional cache/continuation features, read
[point queries](references/point-queries.md).

## Write, inspect, and formalize

1. **State internal semantics in NL.** Initially express the semantics of Require/Ensure
   for every task-local helper and callback, and every loop Inv, in NL. Cover values, bounds, ownership,
   and entry/current relations. Keep supplied top-level and external library
   contracts unchanged; retain necessary With bindings. One isolated NL note
   does not replace these boundary specifications.
   Before submitting, check each call's selected contract, witnesses, and
   consumed, returned and framed resources. At loop entry, back edge and exit,
   check which values and resources survive. Keep justified bounds and
   ownership formal beside the NL meaning. For indirect or flattened reads,
   check both the actual index range and the equality linking the loaded value
   to the logical element. Put completed-result claims at the exit.
   Use [writing specifications](references/writing-specifications.md) for syntax,
   partial/full assertions, alternatives and witnesses. State facts, not requests
   that the verifier accept the program.
2. **Run hybrid execution in the background and formalize in the foreground.**
   Where supported, submit one frozen candidate with `--update-mode step --background`.
   Have a read-only subagent start with that source and its definitions, then check
   available hybrid VCs and trace against them. Prioritize call interfaces and
   loop exits. Send actionable findings as they appear, with the snapshot,
   failing clause, evidence and smallest justified repair. Continue source review
   if an invocation stops early. Otherwise run the step command above.
   Keep editing the current candidate in batches.
   While its specs still contain NL, use `--update-mode gradual` to check each
   batch without calling the updater. Retain the untranslated NL in the source.
   Use gradual feedback to check call witnesses, resource transitions and
   bounds. Keep NL-dependent obligations open. Start a fresh step run only
   when the current candidate needs new NL feedback.
   Review findings against the matching PRE, effects and POST. Recheck changed
   boundaries and mark unreached ones unreviewed. See
   [running the verifier](references/running-verifier.md) and
   [feedback fields](references/feedback-fields.md).
3. **Formalize helper contracts with their callers.** Account for Require's
   premises and consumed resources, Ensure's returned resources, With witnesses
   and return values. Keep invariant semantics in NL at this stage, retaining
   justified formal footprints and bounds; handle mutually recursive interfaces together.
4. **Then formalize invariants and local transformations.** Preserve bounds,
   witnesses, entry values and storage. Read
   [translation checks](references/translation-checks.md) before replacing NL
   with formal assertions, and [resource transitions](references/resource-transitions.md)
   for ownership, Fresh, calls, cutpoints or pending frames.
5. **Rerun the final candidate to the requested level.** Review manual/hybrid VCs
   and coverage for every defined body, including callbacks. Before proof work,
   compare formal cutpoints with the reviewed mixed states: needed values, bounds
   and storage must survive without NL. Check both pure and spatial targets,
   including leftover local cells at full cutpoints. Complete the manual Coq proofs
   when required; export alone is not proof. Use the standard generated auto/manual
   goal-check wrapper and report its trust assumptions. Finish all
   case-module and proof-wrapper edits, re-export from those exact final files,
   then check.
   Adding a missing proof alias after export requires another export even if
   the C and VC statements are unchanged: the earlier receipt binds the earlier
   module bytes. A matching field name or locally compiled lemma does not refresh
   that binding. Wait for proof workers to finish their file edits before this sequence.
   Confirm proof workers actually start and return their assigned files before
   relying on parallel progress. A wait event or a claimed task name alone
   does not establish worker progress. If creation fails, keep those obligations
   explicit and take them back locally or retry.

An earlier formal unfold is useful when an actual predicate already supplies a
known needed resource. Record why it is justified and inspect its VC. Do not
add meaningless NL or weaken the fixed contract to enable execution.

## Diagnose from evidence

Use [diagnosis](references/diagnosis.md) to distinguish a wrong specification,
a missing formal step, a tool failure and an unknown. Explain the clause,
supporting VC/trace, why its premise fails to establish the target, and a repair.
An open VC alone is not evidence of an error.

When the updater closes a path, execution continues with the remaining paths
and exports a `branch-closure` VC. Check the frozen arrival entails `False`.
An open closure remains a proof obligation, even when execution completes.

Read paths separately. Entailment PRE is the available premise and POST its
target; `snapshot_role: call-transition` is the documented exception. Do not use
a target invariant, callee Ensure or bridge POST to prove its own premise.
`SEP` is ownership; `OPTIMISTIC_HEAP` holds conditional observations and may
overlap it. They are not two separated ownership inventories.

For work across several boundaries, use the [staged workflow](references/feedback-workflow.md)
and a short `scratch/boundary-plan.json` recording stage, candidate hash,
feedback, reviewed/uncovered boundaries, judgments and next steps. A small
local diagnosis does not need that plan.
