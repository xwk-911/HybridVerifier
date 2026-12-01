# LLRBT insertion reference is complete

The raw C adaptation is unchanged from its recorded upstream artifact. It builds
an indexed tree from an input array, inserts one additional integer, blackens the
root after every insertion, and returns preorder key/color pairs. All ten original C bodies now have complete native QCP/Rocq proofs.

The case-local `rocq/spec_lib.v` models the actual fixup order: rotate a red right
link left when the left link is black, rotate two consecutive left links right,
then flip two red child links. Rotations and color flips retain node identities.
The pure model also includes insertion, blackened sequential construction,
preorder output, strict BST order, valid colors, equal black heights and the
upstream left-leaning red rules. The full `InsertResult` requires LLRBT validity
and exact set insertion. No balancing requirement has been dropped.

Forty-eight closed Coq lemmas in `rocq/math_audit.v` and
`rocq/balance_audit.v` currently establish:

- Rotations, recoloring, color flips and fixup preserve the inorder sequence
  and the number of nodes.
- Insertion has exactly the old membership plus the inserted integer and adds
  at most one node; sequential construction has exactly input membership.
- Rotations, recoloring, color flips, fixup, insertion and construction preserve
  strict BST order.
- Preorder output has two integers per node.
- A black-height indexed strict invariant is preserved by the exact fixup
  order, including the temporary red-root/red-left-child insertion state.
- Arbitrary input sequences build a valid black-root LLRBT. Final insertion and
  root blackening preserve the full LLRBT invariant and exact set insertion.
  This is `array_client_insert_result`, the pure-model correctness theorem for
  the actual C entry's sequence of operations.

These are universal mathematical model proofs. The complete unchanged C now
also has public/internal contracts, loop and call-state annotations, an indexed
heap representation and a remaining-slot pool. All ten bodies and all 143 native
VC interface fields have passed complete symbolic export and typechecking.

All 143 native fields have closed implementation proofs, including all 45
safety fields and every obligation for the nine helpers and public entry.
`vc_partial_check.v` independently binds each field proof to its exact
`solution_goal` type. The three groundtruth proof files provide a complete
`VC_Correct` module. A fresh native export, full dependency recompilation and
independent `FreshAudit <: solution_goal.VC_Correct` check passed, with only
standard separation-logic framework assumptions. No task proof is admitted.

The public entry proof connects each array-prefix loop iteration to `Built`,
accounts for the exact allocation counter after insertion and root blackening,
and restores the final tree, unused pool, input array and output suffix.
`entry_lemmas.v` supplies these pure state bridges; `vc_entry.v` proves all
fourteen remaining entry fields. The full balancing theorem is used to discharge
the final public contract, including exact set insertion and a black root.

`HeapTree` owns each used node's four integer fields, with valid indices and
colors. `Pool` owns the remaining slots as unspecified writable integer cells;
`pool_step` exposes exactly the next fresh slot. `vc_support.v` proves the
three fixup phases and exact recursive allocation-counter changes.
`write_lemmas.v` proves sequential writes compose into the full preorder while
preserving the original prefix and unwritten suffix. The model does not require a
zero-filled node pool. All caller-owned pool cells remain accounted for at
return, including unused slots. No allocation API or trusted abstract tree
operation replaces any implemented helper.

The public contract retains the full signed-int key domain. It requires an
initial used counter of zero, at least n+1 node slots and 2*(n+1) output cells.
The length bound n<=1073741822 keeps this output capacity in signed int; it is
not a finite-test cutoff. Input, output, counter and node-field storage are
separated. The output contract preserves the unwritten suffix. Raw, public and
annotated C retain identical executable tokens; public C retains only the entry
contract, with private call/loop annotations removed. The complete public task
also passes the frozen dataset C frontend. Internal `left_of` is specified for the nonempty, nonnegative subtree
used by its guarded caller. Its actual C body is retained and verified under
that internal precondition.

`Balanced` is a stronger internal invariant with valid colors, equal black
heights, no red right child and no red parent with a red child. `Almost` permits
a temporary red root with a red left child at the top only. The insertion
induction proves exactly the state needed by each parent fixup. Both imply the
upstream mathematical red rules when accompanied by strict BST order; root
blackening restores the stronger invariant. All input integer sequences are
covered by the construction/final-insertion model theorem. This does not assert
that an arbitrary malformed or weaker intermediate C heap is a valid input.

An additional 251 actual-C outputs are replayed exactly in Coq, including signed
extremes, duplicate keys and ascending/descending sequences. The check proves
logical equality of each key/color preorder sequence, after computing the pure
model. Source-bound compiled model artifacts are checked before import. This is
finite model/implementation agreement evidence and does not replace native VC
proofs. The generated `ModelReplay.v` and actual C output fixtures are retained
in the check directory.

The separate actual-C checker passes 2400 complete inputs and 101 direct
histories containing 25000 insertions, through input length 10000. It checks
exact sets, strict ordering, a black root, no right red edge, no double red edge,
equal black heights, exact preorder pairs, single reachability of every allocated
index, input/guard preservation and untouched unused slots. All these tests are
finite and supplement the universal model and native implementation proofs.

Reproduce from the shared workspace root:

```bash
python3 evaluation/checks/llrbt-insert-reference-20261114/check_public.py
python3 evaluation/maintenance/check_extension.py PV-bench --case AlgoVeri/llrbt_insert --prove
python3 evaluation/maintenance/bind_llrbt_partial.py
python3 evaluation/checks/llrbt-insert-reference-20261114/check_partial.py
python3 evaluation/checks/llrbt-insert-reference-20261114/check_math.py
python3 evaluation/checks/llrbt-insert-reference-20261114/check_finite.py
python3 evaluation/checks/llrbt-insert-reference-20261114/check_model_replay.py
python3 evaluation/checks/llrbt-insert-reference-20261114/check_current.py
```

Current source-bound receipts and checker hashes are stored in that check
directory and linked from `manifest.json` under `reference_progress`.
