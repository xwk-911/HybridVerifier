# Fixed-input specification checklist

## Input preservation

- The C implementation and function signatures are unchanged.
- Supplied `With`/`Require`/`Ensure` clauses are unchanged.
- Original bytes of existing case-local Coq sources are unchanged; additions occur only after the original prefix.

## Entry, preservation, exit

For each invariant, try concrete boundary states and check:

- establishment from the preceding program state;
- preservation on every branch, including non-updating branches;
- capacity boundaries such as `t = n`;
- live-state relations such as `m = m@pre` and pointer identities;
- enough semantic information to derive the fixed Ensure on exit.

## Pure and spatial state

Check integer ranges, overflow conditions, indices, initialized segments, missing cells, frames, and ownership needed by the next statement. A pure semantic predicate does not replace required heap resources, and heap ownership does not imply the mathematical relation.

## Helper definitions

The writer may append definitions or proofs to an existing case-local Coq file or create a new case-local file. Verify imports, names, arities, and actual use by the annotation. Representation is the writer’s choice; prefer the form that makes the VCs provable without changing the fixed theorem.

## Final check

Case-local extensions must contain no `Admitted` or `admit`. Run `scripts/check_coq.py`; only fresh native generation, clean Coq compilation, and `coqchk` establish success.
