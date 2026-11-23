# Annotation candidate check

Use this checklist in the same writer context.

## Fixed inputs

- Executable C tokens are unchanged.
- Function signatures and supplied `With`/`Require`/`Ensure` are unchanged.
- Every pre-existing case-local Coq file still begins with its exact original content.
- Generated goal/auto/goal-check files were produced by the tool, not edited manually.

## Invariants

For every loop, check:

- entry establishes all pure and spatial clauses;
- every body path re-establishes them;
- the negated guard plus invariant proves the next phase or final Ensure;
- scalar bounds, overflow bounds, array indices, `@pre` identities, and live values are retained;
- memory predicates match initialized/uninitialized segments and required read/write access;
- semantic relations connect the current state to the fixed result predicate.

Test boundary cases such as zero length, one element, a full queue/buffer, an empty processed prefix, and a branch that does not update state.

## Supporting Coq content

A helper predicate may be appended to an existing case-local module or placed in a new module. Check that C imports and `Extern Coq` arities match and that Coq can compile the dependency. Do not reject a candidate merely because it uses a recursive definition, a state relation, or a high-order witness; judge whether it is sufficient and internally consistent.

The final trusted gate rejects `Admitted`/`admit` in case-local Coq extensions. No additional style policy is a proof gate.

## Evidence

Run `scripts/run_symexec.py` on the current source, inspect obligations, and repair false ones.
Execution completion or optional feedback is advisory. Export VCs with `--coq --whole-program`, follow
the `vc-proving` skill, and use `scripts/check_coq.py` for clean compilation and `coqchk`.
