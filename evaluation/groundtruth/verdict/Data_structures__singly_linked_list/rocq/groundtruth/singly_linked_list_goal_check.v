From PVbench.Data_structures.singly_linked_list.rocq.groundtruth Require Import singly_linked_list_goal singly_linked_list_proof_auto singly_linked_list_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sll_strategy_proof.
  Include singly_linked_list_proof_auto.
  Include singly_linked_list_proof_manual.
End VC_Correctness.
