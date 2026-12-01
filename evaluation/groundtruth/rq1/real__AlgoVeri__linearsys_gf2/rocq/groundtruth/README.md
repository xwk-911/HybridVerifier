GF(2) QCP/Rocq standard answer

The C implementation has one function body and eight loop invariants.
All 120 native verification conditions have compiled proofs: 62 C safety
conditions, 21 array read/write conditions, and 37 state/return conditions.
A fresh native export, exact goal comparison, and independent implementation
of the complete `VC_Correct` interface all pass.

`solution_proof_auto.v` and `solution_proof_manual.v` implement every native
field. `solution_goal_check.v` checks the complete module signature and prints
every field's assumptions. There are no admitted task proofs or task axioms.
QCP's source-to-VC translation and its framework primitives remain trusted.

The 114 mathematical lemmas in `../helper_lib.v` are checked by
`../math_audit.v`; each is closed under the global context. They connect the
original recursive GF(2) dot product to boolean matrices, prove preservation of
the entire solution set by row operations, justify RREF output construction
and contradiction detection, and connect flat-array updates to row operations.
All native loop transitions, including preservation of the immutable outer
snapshots across the nested elimination loops, are proved.

The original task permits every binary rectangular system with dimensions
between 1 and 100 inclusive. The public contract allows mutation of the matrix
and RHS; a successful result must supply a binary solution of the original
system, and failure must establish that no binary solution exists. No full-rank,
square-matrix, unique-solution, or solvability precondition is added.

`../../normalization.patch` only wraps four existing loop bodies in compound
statements for logical assertions. Its source hashes and zero-fuzz replay are
checked. Existing guards, expressions, runtime statements, and evaluation
order are preserved, including a pivot row equal to the current rank.

Complete reference audit and finite C checks:
`evaluation/checks/gf2-reference-20261113/` from the repository root.
Run `check_reference.py` there to verify the current full evidence. Finite
checks enumerate all binary systems up to 3 by 4, plus random and 100 by 100
boundary systems, using independent assignment/witness/contradiction oracles.
These finite checks supplement the full Rocq proofs. Historical partial
evidence and development proofs are archived in that check directory.
