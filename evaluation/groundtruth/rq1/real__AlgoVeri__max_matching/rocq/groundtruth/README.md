# Maximum bipartite matching reference

`solution_goal.v` is the exact 137-field native interface exported from the
annotated original C. `solution_goal_check.v` supplies the complete
`Check <: VC_Correct` module through the checked case-local proofs. All 51
safety fields, 33 memory fields, 13 automatic fields, and 40 functional fields
have concrete proofs. No generated admitted proof templates are installed.

The reference proves maximum cardinality on the original independent left and
right sizes from 0 through 1000, including empty sides and duplicate valid
input edges. The public `solution_spec.c` retains only the entry contract;
internal loop states and helper lemmas belong to the annotated reference.
The original C is byte-identical to its source receipt. The local `stdlib.h`
explicitly models successful allocations, including empty ownership for
zero-sized allocations; disjoint input-array ownership follows the C interface.

The proof connects the actual matrix, right-mate array, DFS stack, visited bits
and parent array to alternating paths. Failed searches preserve optimality;
reverse parent traversal updates the exact pending path and increases the
matching cardinality by one. The pure foundation contains 145 closed lemmas
and three independent kernel audit theorems. Separate ASan/UBSan/leak checks
cover 154976 calls to the unchanged original C, including rectangular graphs
and depth-1000 augmenting paths. Finite tests supplement the universal proof.

Fresh complete native evidence:
`evaluation/checks/extension-20261114T195347Z-9c448d31/result.json`.
Source-bound component, field-binding, public-task and finite evidence:
`evaluation/checks/max-matching-reference-20261114/`.

Reproduce from the workspace root:

```sh
python3 evaluation/maintenance/check_extension.py PV-bench --case AlgoVeri/max_matching --prove
python3 evaluation/checks/max-matching-reference-20261114/check_current.py
```

QCP's C-to-VC translation and the frozen generic framework remain trusted.
The fresh audit prints every field's assumptions and permits only the recorded
framework primitives and extensionality, without task-specific assumptions.
