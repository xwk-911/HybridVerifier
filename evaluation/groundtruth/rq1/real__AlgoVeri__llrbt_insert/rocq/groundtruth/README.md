# Complete native implementation proof

All 143 native VC interface fields for all ten unchanged original C bodies
are proved. `solution_proof_auto.v` binds the 45 safety fields;
`solution_proof_manual.v` binds the remaining 98 fields. `solution_goal_check.v`
provides `Check <: VC_Correct` and prints assumptions for every field.

Proof bodies live in the parent rocq directory: vc_safety.v, vc_core.v,
vc_rotations.v, vc_colors.v, vc_fixup.v, vc_insert.v, vc_collect.v and vc_entry.v.
The separate vc_partial_check.v binds the same 143 field proofs explicitly to
current solution_goal types. Every proof dependency is source-bound and freshly
compiled by the native --prove gate. An independent FreshAudit module checks the
complete freshly exported interface again.

The 48 closed mathematical model lemmas establish exact set insertion, strict
BST order and full left-leaning red-black balance. The entry proof uses those
lemmas after building from the whole input array and inserting the final key.
All pool cells, tree fields, input storage and the unwritten output suffix are
accounted for. Finite C tests and 251 exact C/Coq output replays supplement the
universal implementation proofs. See ../../REFERENCE_PROGRESS.md for receipts
and reproduction commands.
