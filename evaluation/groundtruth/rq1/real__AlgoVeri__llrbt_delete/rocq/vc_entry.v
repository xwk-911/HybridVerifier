Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import entry_support vc_move_left.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i.

Lemma proof_of_algoveri_llrbt_delete_entail_wit_1:algoveri_llrbt_delete_entail_wit_1.
Proof. unfold algoveri_llrbt_delete_entail_wit_1;left;intros.
 rewrite built_zero,count_empty;cbn[Root HeapTree];entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_2:algoveri_llrbt_delete_entail_wit_2.
Proof. unfold algoveri_llrbt_delete_entail_wit_2;left;intros.
 rewrite !advance_count in *;subst retval.
 rewrite(heap_open nodes_pre (Insert(Built keys i)(Znth i keys 0)(Count(Built keys i))) (insert_present _ _ _)).
 unfold NodeFields;Intros;entailer!;try apply insert_present;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_3:algoveri_llrbt_delete_entail_wit_3.
Proof. unfold algoveri_llrbt_delete_entail_wit_3;right;intros.
 rewrite built_step by lia;rewrite !count_blacken,root_blacken;subst root.
 remember(Insert(Built keys i)(Znth i keys 0)(Count(Built keys i)))as current in *.
 destruct current as[|j k c l r];[contradiction|].
 cbn[Blacken SetColor Root Key Color Left Right HeapTree]in *;unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_4:algoveri_llrbt_delete_entail_wit_4.
Proof. unfold algoveri_llrbt_delete_entail_wit_4;left;intros.
 assert(Hend:Built keys i=Build keys)by(apply built_end;lia);rewrite Hend in *.
 assert(Hp:Present(Build keys))by(apply root_nonnegative_present;lia).
 subst root;rewrite(heap_open nodes_pre(Build keys)Hp);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_5_1:algoveri_llrbt_delete_entail_wit_5_1.
Proof. unfold algoveri_llrbt_delete_entail_wit_5_1;right;intros;red_flags.
 rewrite count_ready,(ready_red(Build keys)ltac:(assumption)ltac:(assumption));subst root.
 remember(Build keys)as current in *;destruct current as[|i k c l r];[contradiction|].
 cbn[SetColor HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_5_2:algoveri_llrbt_delete_entail_wit_5_2.
Proof. unfold algoveri_llrbt_delete_entail_wit_5_2;right;intros;red_flags.
 rewrite(ready_left_red(Build keys)ltac:(assumption));subst root.
 rewrite(heap_open nodes_pre(Build keys)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_5_3:algoveri_llrbt_delete_entail_wit_5_3.
Proof. unfold algoveri_llrbt_delete_entail_wit_5_3;right;intros;red_flags.
 rewrite(ready_right_red(Build keys)ltac:(assumption));subst root.
 rewrite(heap_open nodes_pre(Build keys)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_6:algoveri_llrbt_delete_entail_wit_6.
Proof. unfold algoveri_llrbt_delete_entail_wit_6;intros;rewrite count_ready;subst retval.
 remember(DeleteAt(ReadyToDelete(Build keys))val_pre(Count(Build keys)+1))as current.
 destruct current as[|i k c l r];cbn[HeapTree Root Key Color Left Right];unfold NodeFields;Intros;discharge_view.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_7_1:algoveri_llrbt_delete_entail_wit_7_1.
Proof. unfold algoveri_llrbt_delete_entail_wit_7_1;right;intros.
 pose proof(final_correct keys val_pre)as[Hr[Hll Hc]];pose proof(count_final_le_build keys val_pre);pose proof(count_nonnegative(DeleteFinal keys val_pre)).
 rewrite delete_final_at in *;rewrite ?count_blacken,?root_blacken in *;subst root.
 remember(DeleteAt(ReadyToDelete(Build keys))val_pre(Count(Build keys)+1))as current in *.
 destruct current as[|i k c l r];[contradiction|].
 cbn[Blacken SetColor HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_7_2:algoveri_llrbt_delete_entail_wit_7_2.
Proof. unfold algoveri_llrbt_delete_entail_wit_7_2;left;intros.
 pose proof(final_correct keys val_pre)as[Hr[Hll Hc]].
 assert(Hfinal:DeleteFinal keys val_pre=Empty)by(rewrite delete_final_at,PreH9;reflexivity).
 rewrite Hfinal in *;rewrite PreH9;cbn[Root HeapTree];rewrite count_empty;entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_entail_wit_7_3:algoveri_llrbt_delete_entail_wit_7_3.
Proof. unfold algoveri_llrbt_delete_entail_wit_7_3;left;intros.
 assert(Hend:Built keys i=Build keys)by(apply built_end;lia);rewrite Hend in *;subst root.
 sep_apply(heap_negative nodes_pre(Build keys)ltac:(assumption));Intros.
 pose proof(final_correct keys val_pre)as[Hr[Hll Hc]].
 rewrite(final_build_empty keys val_pre H)in *;rewrite H in *;cbn[HeapTree Root];rewrite count_empty.
 unfold Retired;Exists(@nil Z);cbn[RetiredSlots];entailer!;lia.
Qed.
Lemma proof_of_algoveri_llrbt_delete_return_wit_1:algoveri_llrbt_delete_return_wit_1.
Proof. unfold algoveri_llrbt_delete_return_wit_1;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_1:algoveri_llrbt_delete_partial_solve_wit_1.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_1;intros.
 sep_apply(IntArray.full_split_to_missing_i a_pre i n_pre keys 0 ltac:(lia));entailer!.
Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_2_pure:algoveri_llrbt_delete_partial_solve_wit_2_pure.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_2_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_2:algoveri_llrbt_delete_partial_solve_wit_2.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_2,algoveri_llrbt_delete_partial_solve_wit_2_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_3_pure:algoveri_llrbt_delete_partial_solve_wit_3_pure.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_3_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_3:algoveri_llrbt_delete_partial_solve_wit_3.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_3,algoveri_llrbt_delete_partial_solve_wit_3_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_4_pure:algoveri_llrbt_delete_partial_solve_wit_4_pure.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_4_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_4:algoveri_llrbt_delete_partial_solve_wit_4.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_4,algoveri_llrbt_delete_partial_solve_wit_4_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_5_pure:algoveri_llrbt_delete_partial_solve_wit_5_pure.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_5_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_5:algoveri_llrbt_delete_partial_solve_wit_5.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_5,algoveri_llrbt_delete_partial_solve_wit_5_aux;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_6_pure:algoveri_llrbt_delete_partial_solve_wit_6_pure.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_6_pure;intros;entailer!;lia. Qed.
Lemma proof_of_algoveri_llrbt_delete_partial_solve_wit_6:algoveri_llrbt_delete_partial_solve_wit_6.
Proof. unfold algoveri_llrbt_delete_partial_solve_wit_6,algoveri_llrbt_delete_partial_solve_wit_6_aux;intros;entailer!;lia. Qed.

Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_1.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_2.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_3.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_4.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_5_1.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_5_2.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_5_3.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_6.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_7_1.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_7_2.
Print Assumptions proof_of_algoveri_llrbt_delete_entail_wit_7_3.
Print Assumptions proof_of_algoveri_llrbt_delete_return_wit_1.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_1.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_2_pure.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_2.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_3_pure.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_3.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_4_pure.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_4.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_5_pure.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_5.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_6_pure.
Print Assumptions proof_of_algoveri_llrbt_delete_partial_solve_wit_6.
