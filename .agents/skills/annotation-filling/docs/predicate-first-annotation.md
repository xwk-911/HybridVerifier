# Predicate-design guidance

This note is design guidance, not a proof gate. The writer may choose any sound Coq representation that makes the fixed C program and fixed contract provable.

Prefer predicates that state the mathematical meaning of the current program state:

- processed prefix and unprocessed suffix;
- queue contents and which vertices remain live;
- bounds, permutation, reachability, optimality, or a DP-table meaning;
- the relation between current values and `@pre` values.

A definition that mirrors an algorithm step-for-step can make VCs harder to understand, so use it only when it materially helps. `Fixpoint`, state relations, explicit witnesses, lists, and helper predicates are all permitted. There is no representation allowlist and no style-based rejection.

For every loop, check three logical obligations:

1. Establishment: the pre-state implies the invariant before the first iteration.
2. Preservation: one body execution under the guard re-establishes the invariant.
3. Exit: the invariant plus the negated guard implies the fixed `Ensure` clause.

When the postcondition mentions entry-state data, retain an explicit bridge such as `m == m@pre` or an equivalent fact. When a local or heap fact is needed later, keep it live in the invariant rather than expecting the proof phase to reconstruct lost state.

Existing case-local Coq files have an immutable original byte prefix. You may append definitions and lemmas to them or create additional case-local `.v` files. The final extension check forbids `Admitted` and `admit`; compilation and proof checking still have to succeed.
