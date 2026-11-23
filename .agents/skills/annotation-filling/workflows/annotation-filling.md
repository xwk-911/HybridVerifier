# Annotation filling and repair workflow

One writer performs the entire annotation/Coq loop. There is no controller phase or owner handoff.

## Fixed-input boundary

Read `qcp-lightweight.json` and `RUN_PROMPT.md` for the target paths. You may:

- edit annotation comments in the configured target C;
- add loop invariants, supporting `Assert`, `which implies`, `Import Coq`, and `Extern Coq` declarations;
- append content to a pre-existing case-local Coq `.v` file after its unchanged original prefix;
- create new case-local Coq `.v` files;
- edit the current case manual proof and write reports, checkpoints, and scratch files.

You may not change executable C tokens, function signatures, or supplied `With`/`Require`/`Ensure`. Do not alter or delete any byte in the original prefix of an existing Coq file. Do not hand-edit generated goal, auto, or goal-check files.

## Build the annotation

1. Treat the supplied function contract as the target theorem. If it appears false, report the concrete executable counterexample; do not rewrite it.
2. For each loop, state progress/bounds, live scalar relations, owned memory, and the mathematical relation between the processed state and the final postcondition.
3. Check establishment, every branch of preservation, and the exit-to-Ensure implication.
4. Retain `@pre` identities and live values needed after the loop.
5. Add ordinary `Assert` only at a real call boundary, semantic phase transition, path join, or exit bridge.
6. When a reusable predicate helps, either append it to an already imported case-local Coq module or create/import another case-local module. Choose the location that makes the annotation and Coq dependencies simplest.

New predicates need not follow a prescribed representation. Prefer clear mathematical relations, but proof convenience is legitimate. The host does not impose a predicate allowlist or forbid a particular definition form.

## Feedback loop

Run:

```bash
python3 scripts/run_symexec.py path/to/case.c
```

The command always targets the configured `symexec` endpoint. Do not infer the backend from this skill. Classify failures as syntax/import, pure fact, resource ownership, call instantiation, invariant establishment/preservation/exit, or proof-only difficulty. Repair related failures together, then use annotation-checking.

When the candidate is stable, export VCs with `scripts/run_symexec.py SOURCE.c --coq --whole-program`,
apply the `vc-proving` skill to every fresh manual VC, and run `scripts/check_coq.py CASE_COQ_DIR`.
If Coq exposes a false or under-specified VC, return here and regenerate; do not keep proving stale obligations.
