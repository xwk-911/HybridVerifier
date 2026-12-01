From PVbench.Algorithms.sll_insertion_sort.rocq.groundtruth Require Import sll_insertion_sort_goal sll_insertion_sort_proof_auto sll_insertion_sort_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sll_strategy_proof.
  Include sll_insertion_sort_proof_auto.
  Include sll_insertion_sort_proof_manual.
End VC_Correctness.
