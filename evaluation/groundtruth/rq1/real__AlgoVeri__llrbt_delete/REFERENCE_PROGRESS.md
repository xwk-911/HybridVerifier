# LLRBT deletion reference is complete

The original array-based C implementation is unchanged. It builds from the input
array, performs top-down deletion, blackens the root and returns preorder
key/color pairs. All 15 original C bodies now have complete QCP/Rocq proofs.

The source-bound finite checker in
`evaluation/checks/llrbt-delete-reference-20261114/check_finite.py` passed 8927
public-entry cases, including 6141 present-key and 2786 absent-key deletions,
input permutations, duplicate input keys and signed integer extremes. It also
passed 101 direct histories with 45933 deletion steps, including emptying a
10000-node tree and repeated deletion of absent keys. It inspected 1515630 live
nodes across the suite.

Checks cover exact set difference, strict BST order, black roots, no right red
links, no adjacent red links, equal black height and exact preorder pairs.
Input arrays, guard cells and unused allocation slots remain unchanged. A copied
client body only exposes the local root at return; every such call is compared
byte-for-byte against the actual public entry, including the entire node pool,
output array, return value and used counter. The generated fixture is retained
with its hash. Both execute the original C helpers under UBSan.

Deletion retains the number of allocated nodes even after some become
unreachable. A universal heap proof must account for retired nodes separately
from the live `HeapTree`, while preserving the original allocation counter and
unused slots. It must not silently assert that allocated count equals live set
size, drop retired-node ownership or limit the public task to present keys.

The pure model in `rocq/spec_lib.v` follows the exact move-red-left,
move-red-right, guarded rotation, delete-min and recursive deletion order of the
C. Its recursion bound is one more than the initial node count. The proofs show
that every recursive child fits the remaining bound after the transformations;
there is no finite-input cutoff in the universal theorems.

There are 161 closed model lemmas: 48 reused insertion-foundation lemmas and
113 deletion lemmas. `delete_min_balanced` and `delete_min_functional` prove
preservation of black height and exact minimum removal. `delete_fuel_balanced`
and `delete_fuel_functional` prove arbitrary-key deletion, including absent keys.
`delete_final_result` and `delete_final_input_membership` prove the full
black-root LLRBT invariant and exactly input membership excluding the deleted
key. `delete_final_preorder_bound` proves output capacity for all input arrays.
The model also supports arbitrary strong balanced black-root input trees.

The proof explicitly accounts for the temporary right red link created by
move-red-right: `RightLean` permits it only at the root of the next subtree,
and `SearchReady` carries the key bound needed for the next right descent.
This temporary internal state is eliminated by the exact recursive fixup;
the final contract retains every search-order and LLRBT balancing requirement.

`evaluation/checks/llrbt-delete-reference-20261114/check_model.py` freshly
compiled all seven model files and checked two additional independently stated
summary theorems. All 163 assumption reports are closed under the global
context. `check_model_replay.py` ran the actual unchanged public C entry for
251 cases and proved exact equality of its entire key/color preorder output
with the Coq model, including duplicate keys and signed extremes.

All fifteen original C bodies now have internal contracts, call/loop state
annotations and complete native symbolic exports. The 317-field native interface
has passed complete Coq typechecking. Raw, annotated and public C retain exactly
the same executable tokens; no code, allocator or recursion has been replaced.
The public task retains only the entry contract, with private loop, call and
helper annotations removed, and passes the frozen dataset C frontend.

`Retired` owns the four writable integer fields of every removed node. Its count
is the old live-tree size minus the new size. The original allocation counter
and unused `Pool` remain unchanged by deletion. `heap_retire` converts a complete
retired subtree to these owned slots; it does not drop storage or require node
values to have been zeroed. `RootRemainder` preserves the other fields and right
subtree when `left_of` exposes its returned left subtree. Its contract handles
empty input, as required by the actual deletion callers.

The iterative minimum lookup uses a `LeftPath` context. `context_fold` restores
the whole original tree from its current focus and path. Its postcondition opens
the minimum node and retains every ancestor and sibling in `HeapContext`, so the
caller can read the minimum key before restoring ownership for delete-min.
`CursorRoot` is exactly cursor=Root(focus); keeping that relation opaque to the
native matcher avoids rewriting field addresses during invariant matching.
`CursorTag` is an empty ghost witness marker and owns no runtime storage.

All 317 native fields have closed implementation proofs, including all 85
safety fields and every obligation for all 15 implemented functions. The three
groundtruth proof files provide a complete `Check <: VC_Correct` module.
A fresh original-C native export, complete proof dependency recompilation and
independent `FreshAudit <: solution_goal.VC_Correct` check all passed. Every
field's assumptions are limited to the normal separation-logic framework;
no task proof is admitted or assumed. The separate `vc_partial_check.v` binds
the same 317 field proofs directly to the current native field types.

`vc_move_left.v` and `vc_move_right.v` prove the exact guarded color-movement
operations, retaining the rotation-branch equations across each intermediate
state. `vc_delete_min.v` proves recursive minimum removal and preservation of
retired-node ownership. `vc_delete.v` proves all arbitrary-key deletion paths,
including early leaf returns, absent-key recursion, successor lookup and
replacement, and the exact final fixup. Its continuation predicate records that
the earlier equality/right-empty return was not taken; it is proved from the
actual C guards. `vc_delete_calls.v` discharges all 36 recursive/helper call
precondition fields. `vc_entry.v` proves the entire array-building loop, root
preparation/blackening, full public mathematical contract and output call.

The public contract preserves the allocation counter `Count(Build(keys))` and
unused pool, rather than equating that counter with the final live-tree size.
The live tree and all retired cells are retained in the postcondition. Signed
integer extremes, duplicate input keys, empty arrays, and present or absent
removed keys remain supported. The n<=1073741822 bound is the signed-int output
capacity bound, not a finite-test limit.

Reproduce from the shared workspace root:

```bash
python3 evaluation/checks/llrbt-delete-reference-20261114/check_finite.py
python3 evaluation/maintenance/check_extension.py PV-bench --case AlgoVeri/llrbt_delete --prove
python3 evaluation/maintenance/bind_llrbt_delete_partial.py
python3 evaluation/checks/llrbt-delete-reference-20261114/check_partial.py
python3 evaluation/checks/llrbt-delete-reference-20261114/check_public.py
python3 evaluation/checks/llrbt-delete-reference-20261114/check_model.py
python3 evaluation/checks/llrbt-delete-reference-20261114/check_model_replay.py
python3 evaluation/checks/llrbt-delete-reference-20261114/check_current.py
```
