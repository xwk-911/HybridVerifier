---
name: vc-proving
description: Analyzes generated QCP verification conditions and proves their Coq obligations in the same writer context. Use after VC generation, when a manual proof is incomplete, or when a Coq failure may reveal an annotation gap.
---

# VC analysis and Coq proving

Use this skill in the same writer context; do not create a VC reviewer, proof worker, controller, group plan, or handoff report.

Read [VC analysis](docs/vc-analysis.md) before editing proofs and [forbidden proof shortcuts](docs/forbidden-lemma.md) before final submission.

For separation-logic entailments, read [whole-proof tactics](docs/separation-logic-whole-proof-tactics.md). When relevant, also read:

- [pure proposition patterns](docs/pure-proposition-proof-patterns.md);
- [refinement tactics](docs/refinement-proof-tactics.md);
- [reference cases](docs/reference-cases.md).

## Workflow

1. Run `python3 scripts/run_symexec.py path/to/case.c --coq --whole-program` to obtain fresh native interfaces.
2. Inventory every top-level manual VC and its generated split goals.
3. Analyze whether each obligation follows from its premises before attempting tactics.
4. Prove true obligations in the case manual proof. Put reusable proved helpers in an appended or new case-local Coq module, not in generated goal/auto/goal-check files.
5. If a whole VC is false because a required premise is absent, return to `annotation-filling`, repair the annotation, and regenerate before continuing.
6. Run `python3 scripts/check_coq.py path/to/case/rocq --coq-project _CoqProject`; only its fresh compilation and `coqchk` result establishes completion.

Preserve the fixed executable C, supplied function contracts, and the original prefix of every pre-existing Coq file. Case-local extensions may use any useful representation but must contain no `Admitted` or `admit` at final submission.
