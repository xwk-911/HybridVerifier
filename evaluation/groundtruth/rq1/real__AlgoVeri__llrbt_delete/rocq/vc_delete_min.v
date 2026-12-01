Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import delete_vc_support.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma proof_of_delete_min_node_entail_wit_1:delete_min_node_entail_wit_1.
Proof. unfold delete_min_node_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root]in *;try lia.
 cbn[HeapTree Key Color Left Right];unfold NodeFields;Intros;entailer!;try discriminate;lia.
Qed.
Lemma proof_of_delete_min_node_entail_wit_2:delete_min_node_entail_wit_2.
Proof. unfold delete_min_node_entail_wit_2;right;intros;red_flags.
 rewrite(min_shift_move tree ltac:(assumption)ltac:(assumption)).
 assert(Hleft:Present(Left tree))by(apply root_nonnegative_present;lia).
 sep_apply(root_remainder_close nodes_pre(Left tree));subst h_pre.
 rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_delete_min_node_entail_wit_3_1:delete_min_node_entail_wit_3_1.
Proof. unfold delete_min_node_entail_wit_3_1;left;intros.
 assert(Hp:Present(MinShift tree))by(apply min_shift_present;apply left_present_parent;assumption).
 assert(Hcount:Count(MinShift tree)=Count tree)by apply count_min_shift.
 assert(Hbudget:Count(Left(MinShift tree))<fuel-1)by(apply left_budget;[exact Hp|lia]).
 subst retval;rewrite<-PreH5;rewrite(heap_open nodes_pre(MinShift tree)Hp);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_delete_min_node_entail_wit_3_2:delete_min_node_entail_wit_3_2.
Proof. unfold delete_min_node_entail_wit_3_2;right;intros;red_flags.
 assert(Hbudget:Count(Left tree)<fuel-1)by(apply left_budget;assumption).
 assert(Hleft:Present(Left tree))by(apply root_nonnegative_present;lia).
 rewrite(min_shift_red_left tree ltac:(assumption));entailer!;lia.
Qed.
Lemma proof_of_delete_min_node_entail_wit_3_3:delete_min_node_entail_wit_3_3.
Proof. unfold delete_min_node_entail_wit_3_3;right;intros;red_flags.
 assert(Hbudget:Count(Left tree)<fuel-1)by(apply left_budget;assumption).
 assert(Hleft:Present(Left tree))by(apply root_nonnegative_present;lia).
 rewrite(min_shift_red_leftleft tree ltac:(assumption));sep_apply(root_remainder_close nodes_pre(Left tree));entailer!;lia.
Qed.
Lemma proof_of_delete_min_node_entail_wit_4:delete_min_node_entail_wit_4.
Proof. unfold delete_min_node_entail_wit_4;right;intros.
 rewrite(min_prepared_delta tree fuel ltac:(assumption));unfold MinPrepared;subst h retval.
 remember(MinShift tree)as current in *;destruct current as[|i k c l r];[contradiction|].
 cbn[WithLeft HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_delete_min_node_return_wit_1:delete_min_node_return_wit_1.
Proof. unfold delete_min_node_return_wit_1;left;intros.
 rewrite(delete_min_step tree fuel ltac:(assumption)ltac:(assumption)),count_fixup;entailer!.
Qed.
Lemma proof_of_delete_min_node_return_wit_2:delete_min_node_return_wit_2.
Proof. unfold delete_min_node_return_wit_2;right;intros.
 sep_apply(heap_negative nodes_pre(Left tree)ltac:(assumption));Intros.
 rewrite(delete_min_leaf tree fuel ltac:(assumption)ltac:(assumption)),count_empty,Z.sub_0_r;cbn[Root HeapTree].
 eapply derivable1_trans with(y:=HeapTree nodes_pre tree).
 - subst h_pre;rewrite(heap_open nodes_pre tree ltac:(assumption));rewrite H;cbn[HeapTree];unfold NodeFields;entailer!;lia.
 - sep_apply(heap_retire nodes_pre tree);entailer!.
Qed.
Lemma proof_of_delete_min_node_return_wit_3:delete_min_node_return_wit_3.
Proof. unfold delete_min_node_return_wit_3;left;intros;subst h_pre;destruct tree.
 - rewrite delete_min_empty;change(Count Empty)with 0;cbn[Root HeapTree];eapply derivable1_trans;[apply(retired_zero nodes_pre)|entailer!].
 - cbn[HeapTree Root]in *;Intros;exfalso;lia.
Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_1_pure:delete_min_node_partial_solve_wit_1_pure.
Proof. unfold delete_min_node_partial_solve_wit_1_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_1:delete_min_node_partial_solve_wit_1.
Proof. unfold delete_min_node_partial_solve_wit_1,delete_min_node_partial_solve_wit_1_aux;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_2_pure:delete_min_node_partial_solve_wit_2_pure.
Proof. unfold delete_min_node_partial_solve_wit_2_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_2:delete_min_node_partial_solve_wit_2.
Proof. unfold delete_min_node_partial_solve_wit_2,delete_min_node_partial_solve_wit_2_aux;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_3_pure:delete_min_node_partial_solve_wit_3_pure.
Proof. unfold delete_min_node_partial_solve_wit_3_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_3:delete_min_node_partial_solve_wit_3.
Proof. unfold delete_min_node_partial_solve_wit_3,delete_min_node_partial_solve_wit_3_aux;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_4_pure:delete_min_node_partial_solve_wit_4_pure.
Proof. unfold delete_min_node_partial_solve_wit_4_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_4:delete_min_node_partial_solve_wit_4.
Proof. unfold delete_min_node_partial_solve_wit_4,delete_min_node_partial_solve_wit_4_aux;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_5_pure:delete_min_node_partial_solve_wit_5_pure.
Proof. unfold delete_min_node_partial_solve_wit_5_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_5:delete_min_node_partial_solve_wit_5.
Proof. unfold delete_min_node_partial_solve_wit_5,delete_min_node_partial_solve_wit_5_aux;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_6_pure:delete_min_node_partial_solve_wit_6_pure.
Proof. unfold delete_min_node_partial_solve_wit_6_pure;intros;entailer!. Qed.
Lemma proof_of_delete_min_node_partial_solve_wit_6:delete_min_node_partial_solve_wit_6.
Proof. unfold delete_min_node_partial_solve_wit_6,delete_min_node_partial_solve_wit_6_aux;intros;entailer!. Qed.

Print Assumptions proof_of_delete_min_node_entail_wit_1.
Print Assumptions proof_of_delete_min_node_entail_wit_2.
Print Assumptions proof_of_delete_min_node_entail_wit_3_1.
Print Assumptions proof_of_delete_min_node_entail_wit_3_2.
Print Assumptions proof_of_delete_min_node_entail_wit_3_3.
Print Assumptions proof_of_delete_min_node_entail_wit_4.
Print Assumptions proof_of_delete_min_node_return_wit_1.
Print Assumptions proof_of_delete_min_node_return_wit_2.
Print Assumptions proof_of_delete_min_node_return_wit_3.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_1_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_1.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_2_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_2.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_3_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_3.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_4_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_4.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_5_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_5.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_6_pure.
Print Assumptions proof_of_delete_min_node_partial_solve_wit_6.
