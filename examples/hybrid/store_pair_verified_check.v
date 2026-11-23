From Coq Require Import ZArith Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From HybridExamples Require Import store_pair_verified_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

(* Supply every exported obligation explicitly. The generated automatic file
   is unchanged and is not imported by this proof module. *)
Module VerifiedStorePair : VC_Correct.
  Lemma proof_of_store_pair_safety_wit_1 : store_pair_safety_wit_1.
  Proof. LLM_pre_process ltac:(lia || nia || int_auto). Qed.

  Lemma proof_of_store_pair_safety_wit_2 : store_pair_safety_wit_2.
  Proof. LLM_pre_process ltac:(lia || nia || int_auto). Qed.

  Lemma proof_of_store_pair_safety_wit_3 : store_pair_safety_wit_3.
  Proof. LLM_pre_process ltac:(lia || nia || int_auto). Qed.

  Lemma proof_of_store_pair_return_wit_1 : store_pair_return_wit_1.
  Proof.
    LLM_pre_process ltac:(lia || nia || int_auto).
    subst x_pre y_pre. simpl. entailer!.
  Qed.
End VerifiedStorePair.

Print Assumptions VerifiedStorePair.proof_of_store_pair_return_wit_1.
