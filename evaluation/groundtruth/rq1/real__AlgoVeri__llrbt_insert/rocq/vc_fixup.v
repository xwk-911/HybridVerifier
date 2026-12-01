Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import vc_support vc_rotations.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma proof_of_fixup_rb_entail_wit_1:fixup_rb_entail_wit_1.
Proof. exact vc_rotations.proof_of_rotate_left_rb_entail_wit_1.
Qed.

Lemma proof_of_fixup_rb_entail_wit_2:fixup_rb_entail_wit_2.
Proof. unfold fixup_rb_entail_wit_2;right;intros;red_flags.
 assert(Hs:First tree=RotateLeft tree)by(apply first_rotate;assumption).
 rewrite Hs;subst h;rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_entail_wit_3_1:fixup_rb_entail_wit_3_1.
Proof. unfold fixup_rb_entail_wit_3_1;left;intros.
 assert(Hp:Present(RotateLeft tree))by(apply rotate_left_present;assumption).
 rewrite PreH6;subst retval;rewrite(heap_open nodes_pre(RotateLeft tree)Hp);unfold NodeFields;Intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_entail_wit_3_2:fixup_rb_entail_wit_3_2.
Proof. unfold fixup_rb_entail_wit_3_2;left;intros;red_flags.
 rewrite(first_no_right tree ltac:(assumption));entailer!.
Qed.

Lemma proof_of_fixup_rb_entail_wit_3_3:fixup_rb_entail_wit_3_3.
Proof. unfold fixup_rb_entail_wit_3_3;left;intros;red_flags.
 rewrite(first_red_left tree ltac:(assumption));entailer!.
Qed.

Lemma proof_of_fixup_rb_entail_wit_4:fixup_rb_entail_wit_4.
Proof. unfold fixup_rb_entail_wit_4;right;intros;red_flags.
 assert(Hs:Second tree=RotateRight(First tree))by(apply second_rotate;assumption).
 rewrite Hs;subst h.
 rewrite(heap_open nodes_pre(First tree)ltac:(assumption)),(heap_open nodes_pre(Left(First tree))ltac:(assumption)).
 unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_entail_wit_5_1:fixup_rb_entail_wit_5_1.
Proof. unfold fixup_rb_entail_wit_5_1;left;intros.
 assert(Hp:Present(RotateRight(First tree)))by(apply rotate_right_present;assumption).
 rewrite PreH6;subst retval;rewrite(heap_open nodes_pre(RotateRight(First tree))Hp);unfold NodeFields;Intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_entail_wit_5_2:fixup_rb_entail_wit_5_2.
Proof. unfold fixup_rb_entail_wit_5_2;left;intros;red_flags.
 rewrite(second_no_left tree ltac:(assumption));entailer!.
Qed.

Lemma proof_of_fixup_rb_entail_wit_5_3:fixup_rb_entail_wit_5_3.
Proof. unfold fixup_rb_entail_wit_5_3;right;intros;red_flags.
 rewrite(second_no_leftleft tree ltac:(assumption)).
 rewrite(heap_open nodes_pre(Left(First tree))ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_entail_wit_6:fixup_rb_entail_wit_6.
Proof. unfold fixup_rb_entail_wit_6;right;intros;red_flags.
 assert(Hs:Fixup tree=FlipColors(Second tree))by(apply fixup_flip;assumption).
 rewrite Hs;subst h;rewrite(heap_open nodes_pre(Second tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_return_wit_1:fixup_rb_return_wit_1.
Proof. unfold fixup_rb_return_wit_1;left;intros;rewrite PreH5,root_flip;entailer!.
Qed.

Lemma proof_of_fixup_rb_return_wit_2:fixup_rb_return_wit_2.
Proof. unfold fixup_rb_return_wit_2;right;intros;red_flags.
 rewrite(fixup_no_left tree ltac:(assumption));subst h.
 rewrite(heap_open nodes_pre(Second tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_return_wit_3:fixup_rb_return_wit_3.
Proof. unfold fixup_rb_return_wit_3;right;intros;red_flags.
 rewrite(fixup_no_right tree ltac:(assumption));subst h.
 rewrite(heap_open nodes_pre(Second tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_fixup_rb_return_wit_4:fixup_rb_return_wit_4.
Proof. unfold fixup_rb_return_wit_4;left;intros;subst h_pre;destruct tree as[|i k c l r].
 - cbn[Fixup IsRed Left Right Color Root HeapTree];entailer!.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_1_pure:fixup_rb_partial_solve_wit_1_pure.
Proof. unfold fixup_rb_partial_solve_wit_1_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_1:fixup_rb_partial_solve_wit_1.
Proof. unfold fixup_rb_partial_solve_wit_1,fixup_rb_partial_solve_wit_1_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_2_pure:fixup_rb_partial_solve_wit_2_pure.
Proof. unfold fixup_rb_partial_solve_wit_2_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_2:fixup_rb_partial_solve_wit_2.
Proof. unfold fixup_rb_partial_solve_wit_2,fixup_rb_partial_solve_wit_2_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_3_pure:fixup_rb_partial_solve_wit_3_pure.
Proof. unfold fixup_rb_partial_solve_wit_3_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_3:fixup_rb_partial_solve_wit_3.
Proof. unfold fixup_rb_partial_solve_wit_3,fixup_rb_partial_solve_wit_3_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_4_pure:fixup_rb_partial_solve_wit_4_pure.
Proof. unfold fixup_rb_partial_solve_wit_4_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_4:fixup_rb_partial_solve_wit_4.
Proof. unfold fixup_rb_partial_solve_wit_4,fixup_rb_partial_solve_wit_4_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_5_pure:fixup_rb_partial_solve_wit_5_pure.
Proof. unfold fixup_rb_partial_solve_wit_5_pure;left;intros;red_flags.
 assert(Hp:Present(Left(First tree)))by(apply red_present;assumption).
 rewrite(heap_open nodes_pre(Left(First tree))Hp);Intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_5:fixup_rb_partial_solve_wit_5.
Proof. unfold fixup_rb_partial_solve_wit_5,fixup_rb_partial_solve_wit_5_aux;intros.
 assert(Hp:Present(Left(First tree)))by(apply red_present;eapply red_flag_nonzero;eauto).
 rewrite(heap_open nodes_pre(Left(First tree))Hp);Intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_6_pure:fixup_rb_partial_solve_wit_6_pure.
Proof. unfold fixup_rb_partial_solve_wit_6_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_6:fixup_rb_partial_solve_wit_6.
Proof. unfold fixup_rb_partial_solve_wit_6,fixup_rb_partial_solve_wit_6_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_7_pure:fixup_rb_partial_solve_wit_7_pure.
Proof. unfold fixup_rb_partial_solve_wit_7_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_7:fixup_rb_partial_solve_wit_7.
Proof. unfold fixup_rb_partial_solve_wit_7,fixup_rb_partial_solve_wit_7_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_8_pure:fixup_rb_partial_solve_wit_8_pure.
Proof. unfold fixup_rb_partial_solve_wit_8_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_8:fixup_rb_partial_solve_wit_8.
Proof. unfold fixup_rb_partial_solve_wit_8,fixup_rb_partial_solve_wit_8_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_9_pure:fixup_rb_partial_solve_wit_9_pure.
Proof. unfold fixup_rb_partial_solve_wit_9_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_9:fixup_rb_partial_solve_wit_9.
Proof. unfold fixup_rb_partial_solve_wit_9,fixup_rb_partial_solve_wit_9_aux;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_10_pure:fixup_rb_partial_solve_wit_10_pure.
Proof. unfold fixup_rb_partial_solve_wit_10_pure;intros;entailer!.
Qed.

Lemma proof_of_fixup_rb_partial_solve_wit_10:fixup_rb_partial_solve_wit_10.
Proof. unfold fixup_rb_partial_solve_wit_10,fixup_rb_partial_solve_wit_10_aux;intros;entailer!.
Qed.

Print Assumptions proof_of_fixup_rb_entail_wit_1.
Print Assumptions proof_of_fixup_rb_entail_wit_2.
Print Assumptions proof_of_fixup_rb_entail_wit_3_1.
Print Assumptions proof_of_fixup_rb_entail_wit_3_2.
Print Assumptions proof_of_fixup_rb_entail_wit_3_3.
Print Assumptions proof_of_fixup_rb_entail_wit_4.
Print Assumptions proof_of_fixup_rb_entail_wit_5_1.
Print Assumptions proof_of_fixup_rb_entail_wit_5_2.
Print Assumptions proof_of_fixup_rb_entail_wit_5_3.
Print Assumptions proof_of_fixup_rb_entail_wit_6.
Print Assumptions proof_of_fixup_rb_return_wit_1.
Print Assumptions proof_of_fixup_rb_return_wit_2.
Print Assumptions proof_of_fixup_rb_return_wit_3.
Print Assumptions proof_of_fixup_rb_return_wit_4.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_1_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_1.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_2_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_2.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_3_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_3.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_4_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_4.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_5_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_5.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_6_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_6.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_7_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_7.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_8_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_8.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_9_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_9.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_10_pure.
Print Assumptions proof_of_fixup_rb_partial_solve_wit_10.
