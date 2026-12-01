# Complete native implementation proof

All 317 native VC fields for all 15 unchanged original C bodies are proved.
solution_proof_auto.v binds the 85 safety fields; solution_proof_manual.v binds
the other 232 fields. solution_goal_check.v supplies Check <: VC_Correct and
prints assumptions for every field. No generated admitted templates are used.

The proof bodies live in the parent rocq directory's vc_*.v files.
vc_partial_check.v also binds every proved term to its exact native field type.
The native --prove gate freshly exports all C bodies, checks the stored native
interface byte-for-byte, recompiles every proof dependency and checks another
independent FreshAudit module against the full actual native interface.

The pure model proves exact set difference, strict BST order, full LLRBT
balance, a black root and output capacity. The native proof establishes that
the actual C implements that model while retaining live and retired node
storage, the original allocation counter, unused pool, input array and output
suffix. See ../../REFERENCE_PROGRESS.md and manifest.json reference_progress
for source-bound receipts and reproduction commands.
