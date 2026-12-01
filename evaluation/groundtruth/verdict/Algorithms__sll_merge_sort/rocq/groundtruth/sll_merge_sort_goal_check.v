From PVbench.Algorithms.sll_merge_sort.rocq.groundtruth Require Import sll_merge_sort_goal sll_merge_sort_proof_auto sll_merge_sort_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sll_strategy_proof.
  Include safeexec_strategy_proof.
  Include sll_merge_sort_proof_auto.
  Include sll_merge_sort_proof_manual.
End VC_Correctness.
