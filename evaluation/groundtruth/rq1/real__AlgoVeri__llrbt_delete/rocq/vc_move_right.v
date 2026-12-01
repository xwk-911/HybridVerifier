Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import move_support.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma proof_of_move_red_right_entail_wit_1:move_red_right_entail_wit_1.
Proof. unfold move_red_right_entail_wit_1;intros;subst h_pre.
 replace(Root tree)with(Root(FlipColors tree))by apply root_flip.
 remember(FlipColors tree)as current;destruct current as[|i k c l r].
 - eapply derivable1_trans;[|apply derivable1_orp_intros2];cbn[HeapTree Root];entailer!.
 - eapply derivable1_trans;[|apply derivable1_orp_intros1];cbn[HeapTree Root Key Color Left Right];unfold NodeFields;Intros;entailer!;try discriminate;lia.
Qed.
Lemma proof_of_move_red_right_entail_wit_2:move_red_right_entail_wit_2.
Proof. unfold move_red_right_entail_wit_2;right;intros;red_flags.
 rewrite(move_right_rotate tree ltac:(assumption)ltac:(assumption));subst h.
 sep_apply(root_remainder_close nodes_pre(Left(FlipColors tree))).
 rewrite(heap_open nodes_pre(FlipColors tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_move_red_right_entail_wit_3:move_red_right_entail_wit_3.
Proof. unfold move_red_right_entail_wit_3;intros;entailer!. Qed.
Lemma proof_of_move_red_right_return_wit_1:move_red_right_return_wit_1.
Proof. unfold move_red_right_return_wit_1;left;intros;rewrite PreH2,root_flip;entailer!. Qed.
Lemma proof_of_move_red_right_return_wit_2:move_red_right_return_wit_2.
Proof. unfold move_red_right_return_wit_2;left;intros;rewrite(move_right_empty tree ltac:(assumption));cbn[Root HeapTree];entailer!. Qed.
Lemma proof_of_move_red_right_return_wit_3:move_red_right_return_wit_3.
Proof. unfold move_red_right_return_wit_3;right;intros;red_flags.
 rewrite(move_right_no_red tree ltac:(assumption));subst h.
 sep_apply(root_remainder_close nodes_pre(Left(FlipColors tree))).
 rewrite(heap_open nodes_pre(FlipColors tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_move_red_right_partial_solve_wit_1_pure:move_red_right_partial_solve_wit_1_pure.
Proof. unfold move_red_right_partial_solve_wit_1_pure;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_1:move_red_right_partial_solve_wit_1.
Proof. unfold move_red_right_partial_solve_wit_1,move_red_right_partial_solve_wit_1_aux;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_2_pure:move_red_right_partial_solve_wit_2_pure.
Proof. unfold move_red_right_partial_solve_wit_2_pure;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_2:move_red_right_partial_solve_wit_2.
Proof. unfold move_red_right_partial_solve_wit_2,move_red_right_partial_solve_wit_2_aux;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_3_pure:move_red_right_partial_solve_wit_3_pure.
Proof. unfold move_red_right_partial_solve_wit_3_pure;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_3:move_red_right_partial_solve_wit_3.
Proof. unfold move_red_right_partial_solve_wit_3,move_red_right_partial_solve_wit_3_aux;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_4_pure:move_red_right_partial_solve_wit_4_pure.
Proof. unfold move_red_right_partial_solve_wit_4_pure;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_4:move_red_right_partial_solve_wit_4.
Proof. unfold move_red_right_partial_solve_wit_4,move_red_right_partial_solve_wit_4_aux;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_5_pure:move_red_right_partial_solve_wit_5_pure.
Proof. unfold move_red_right_partial_solve_wit_5_pure;intros;entailer!. Qed.
Lemma proof_of_move_red_right_partial_solve_wit_5:move_red_right_partial_solve_wit_5.
Proof. unfold move_red_right_partial_solve_wit_5,move_red_right_partial_solve_wit_5_aux;intros;entailer!. Qed.

Print Assumptions proof_of_move_red_right_entail_wit_1.
Print Assumptions proof_of_move_red_right_entail_wit_2.
Print Assumptions proof_of_move_red_right_entail_wit_3.
Print Assumptions proof_of_move_red_right_return_wit_1.
Print Assumptions proof_of_move_red_right_return_wit_2.
Print Assumptions proof_of_move_red_right_return_wit_3.
Print Assumptions proof_of_move_red_right_partial_solve_wit_1_pure.
Print Assumptions proof_of_move_red_right_partial_solve_wit_1.
Print Assumptions proof_of_move_red_right_partial_solve_wit_2_pure.
Print Assumptions proof_of_move_red_right_partial_solve_wit_2.
Print Assumptions proof_of_move_red_right_partial_solve_wit_3_pure.
Print Assumptions proof_of_move_red_right_partial_solve_wit_3.
Print Assumptions proof_of_move_red_right_partial_solve_wit_4_pure.
Print Assumptions proof_of_move_red_right_partial_solve_wit_4.
Print Assumptions proof_of_move_red_right_partial_solve_wit_5_pure.
Print Assumptions proof_of_move_red_right_partial_solve_wit_5.
