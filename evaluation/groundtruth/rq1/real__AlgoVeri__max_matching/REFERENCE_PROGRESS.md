# Maximum bipartite matching: mathematical components checked

The full native QCP/Rocq reference remains pending. No C code was changed and
this case does not yet count among the completed references.

All original C bodies have now been exported. The fresh native interface has
137 fields and passes complete Coq typechecking. There are currently 123 closed
native field proofs: all 51 safety fields, all 33 allocation/array-access fields,
12 associated pure fields, the return field, and 26 functional/heap fields.
The remaining 14 fields concern
functional invariants and heap-state transitions. Individual field proofs are
conditional on their generated premises; their coverage does not establish the
whole C function until the remaining invariant obligations are proved.

`rocq/operational.v` gives explicit representations of the adjacency matrix,
matching array, seen bits, parent paths, DFS stack and completed rows. At the
matched push, `PushReady` represents the newly discovered mate in a virtual
extended stack before the two physical array stores. The pre-push physical
stack cannot yet be required to cover that new left. The augmentation state
splits a complete path into a pending prefix and an already written suffix;
the live matching array represents `ReverseFlip` on that suffix. These state
definitions are not axioms. Their initialization, transitions and mathematical
postconditions are among the remaining native obligations.

The boundary in `rocq/spec_lib.v` follows the upstream maximum-cardinality
specification. A matching consists of graph edges with distinct left endpoints
and distinct right endpoints. `Maximum` compares its length with every valid
matching. The left and right sizes remain independent; the upstream domain
includes zero sizes and allows each side up to 1000 vertices. Duplicate input
edges denote the same graph. The mathematical theorems have no finite test
cutoff or square-graph restriction.

The current nine-file Coq dependency closure contains 94 closed component
lemmas. A separate `ModelAudit.v` states three summary theorems independently.
All 97 assumption reports are closed under the global context. This includes
the 56 original matching/path lemmas and 38 array, initialization, scan and DFS
support lemmas. Rectangular matrix coordinates retain independent dimensions.

The proof components establish:

- Extending the admitted left prefix by one can increase the maximum by at
  most one. A valid augmentation increasing its size by one is therefore
  maximum on the enlarged prefix.
- On failed search, the reached-left/seen-right closure certifies that no
  larger matching exists. The proof partitions each competing matching by
  its right endpoints and builds a valid old-prefix replacement matching;
  it does not confuse a locally maximal matching with a maximum matching.
- Flipping a simple alternating path preserves both endpoint uniqueness and
  graph-edge validity, and increases cardinality by exactly one. Performing
  the replacements from the free end gives the same result as forward
  replacement, despite transient duplicate left endpoints during C writes.
- The ghost path of an active DFS frame can be extended when following a
  matched right, and becomes an augmenting path on finding a free right.
  Seen-set growth preserves the path facts.
- A previously unseen matched right discovers a new left. Distinct valid
  left vertices bound stack length and justify room before a matched push.

`evaluation/checks/max-matching-reference-20261114/check_model.py` freshly
compiles the entire case-local dependency closure and the independent audit.
The receipt binds all case C/Coq/header inputs, upstream source specifications,
checker source and compiler commands. It explicitly reports
`native_implementation_proof_checked: false` and `complete_reference: false`.

`check_finite.py` links the actual unchanged `solution.c` as a separate
translation unit under ASan/UBSan and leak detection. Its independent oracle
uses right-subset dynamic programming. It passed 154976 calls: 149926 exhaustive
calls over all 0..4 by 0..4 graphs, each also with a reversed duplicate edge
list; 5000 deterministic random graphs with independently sized sides; and
50 structured/boundary cases, including an augmenting chain of length 1000,
failed searches, empty sides and highly rectangular graphs. Input arrays are
checked unchanged. These bounded checks supplement the universal mathematical
components and do not qualify the native implementation as proved.

`check_partial.py` freshly compiles the dependency closure of the closed native
proofs and `vc_partial_check.v`, whose definitions have the exact types of the
current native interface fields. The raw, annotated and public C files have
identical executable tokens. `check_public.py` uses the frozen dataset frontend
to parse the complete public task, retaining only the entry contract and no
private loop/call annotations. No implemented helper is abstracted away.

The case-local `rocq/stdlib.h` records an explicit successful-allocation libc
environment because the original unchecked allocations do not handle failure.
This environment does not restrict left/right graph sizes or replace a C body.
The native receipt binds this header. Empty allocations permit empty ownership.

The initial matching-array phase no longer exports a function-scope `Given`
matrix. Its matrix snapshots are existential, so loop framing can choose the
current matrix when reconstructing the completed build fact. This removes a
requirement to prove a fact about an unrelated, forgotten initial snapshot.
The generated native interface still has 137 fields. No C token changed.

Next required work is to prove the 14 remaining functional/heap obligations:
maintain the parent/seen forest and row closures when skipping or discovering
edges; justify matched pushes, row exit and stack pops; certify search exit;
and prove that the actual parent-following writes realize `ReverseFlip` and
its cardinality increase. The scan that finds a current left's old right is
proved assuming the unique-target assertion; establishing that assertion from
the pending path is still required. A full `Check <: VC_Correct` module and fresh
complete interface audit are still required before reference qualification.
