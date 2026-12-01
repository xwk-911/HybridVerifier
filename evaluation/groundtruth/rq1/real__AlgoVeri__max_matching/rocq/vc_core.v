Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import helper_lib array_lemmas search_array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i IntArray.undef_full IntArray.undef_seg.

Lemma proof_of_algoveri_max_matching_entail_wit_1:algoveri_max_matching_entail_wit_1.
Proof.
  unfold algoveri_max_matching_entail_wit_1;right;intros.
  pose proof(build_initial left_size_pre right_size_pre us vs PreH1 PreH3);entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_2:algoveri_max_matching_entail_wit_2.
Proof.
  unfold algoveri_max_matching_entail_wit_2;right;intros.
  pose proof(input_edge_bounds left_size_pre right_size_pre us vs i PreH9 ltac:(lia))as[Hu Hv].
  pose proof(matrix_index _ _ _ _ Hu Hv);unfold Vertex in Hu,Hv;entailer!;nia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_3:algoveri_max_matching_entail_wit_3.
Proof.
  unfold algoveri_max_matching_entail_wit_3;right;intros.
  assert(Hnext:BuildState left_size_pre right_size_pre us vs(i+1)
    (replace_Znth(Znth i us 0*right_size_pre+Znth i vs 0)1 mm_matrix_1_2)).
  { eapply build_step;eauto;lia. }
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_4:algoveri_max_matching_entail_wit_4.
Proof.
  unfold algoveri_max_matching_entail_wit_4;right;intros.
  assert(i=m_pre)by lia;subst i;entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_5:algoveri_max_matching_entail_wit_5.
Proof. unfold algoveri_max_matching_entail_wit_5;right;intros;unfold Unseen;entailer!. Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_6:algoveri_max_matching_entail_wit_6.
Proof. unfold algoveri_max_matching_entail_wit_6;right;intros;rewrite unseen_step by lia;entailer!. Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_7:algoveri_max_matching_entail_wit_7.
Proof.
  unfold algoveri_max_matching_entail_wit_7;right;intros.
  assert(r=right_size_pre)by lia;subst r;entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_8:algoveri_max_matching_entail_wit_8.
Proof.
  unfold algoveri_max_matching_entail_wit_8;right;intros.
  assert(Hinit:OuterState left_size_pre right_size_pre us vs 0 0 mm_matrix_4(Unseen right_size_pre)).
  { apply outer_initial;try assumption;replace(Zlength us)with m_pre by lia;assumption. }
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_9:algoveri_max_matching_entail_wit_9.
Proof.
  unfold algoveri_max_matching_entail_wit_9;right;intros.
  destruct(outer_open _ _ _ _ _ _ _ _ PreH14)as[pairs Hold].
  Exists pairs;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_10:algoveri_max_matching_entail_wit_10.
Proof. unfold algoveri_max_matching_entail_wit_10;right;intros;unfold Unseen;entailer!. Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_11:algoveri_max_matching_entail_wit_11.
Proof. unfold algoveri_max_matching_entail_wit_11;right;intros;rewrite unseen_step by lia;entailer!. Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_12:algoveri_max_matching_entail_wit_12.
Proof.
  unfold algoveri_max_matching_entail_wit_12;right;intros.
  assert(i=right_size_pre)by lia;subst i;unfold EmptyInts;entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_13:algoveri_max_matching_entail_wit_13.
Proof.
  unfold algoveri_max_matching_entail_wit_13;right;intros.
  pose proof(search_initial(GraphEdges us vs)left right_size_pre mm_old_9 ltac:(lia)ltac:(lia))as Hinitial.
  Exists (@nil Z);unfold EmptyInts;cbn[app];entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_14:algoveri_max_matching_entail_wit_14.
Proof.
  unfold algoveri_max_matching_entail_wit_14;left;intros.
  prop_apply(IntArray.full_Zlength stack_left top mm_stack_12).
  Intros.
  assert(Hlen:Zlength mm_stack_12=top)by assumption.
  pose proof(search_top_values _ _ _ _ _ _ _ _ _ _ _ PreH24 Hlen ltac:(lia))as[Hx Hr].
  entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_15:algoveri_max_matching_entail_wit_15.
Proof.
  unfold algoveri_max_matching_entail_wit_15;left;intros.
  prop_apply(IntArray.full_Zlength stack_left top mm_stack_12);Intros.
  assert(Hlen:Zlength mm_stack_12=top)by assumption.
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ PreH24)as Hsteps.
  assert(Hsize:StackSize mm_stack_12 top)by exact Hlen.
  subst augment_right.
  assert(Hrow:RowState(GraphEdges us vs)left right_size_pre mm_old_9 mm_seen_values_10 mm_parents_11
    mm_stack_12 mm_steps_13 mm_finished_14(Znth(top-1)mm_stack_12 0)(Znth(top-1)mm_steps_13 0)).
  { unfold RowState;split;[exact PreH24|]. rewrite Hlen,<-Hsteps,Hlen;auto. }
  Exists mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_16:algoveri_max_matching_entail_wit_16.
Proof.
  unfold algoveri_max_matching_entail_wit_16;left;intros.
  prop_apply(IntArray.full_Zlength stack_left top mm_stack_17);Intros.
  assert(Hlen:Zlength mm_stack_17=top)by assumption.
  pose proof PreH30 as[Hstate Hrest].
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hsteps.
  pose proof(row_store_next _ _ _ _ _ _ _ _ _ _ _ PreH30)as Hopen.
  assert(Hnext:Zlength mm_steps_18=top)by lia;rewrite Hnext in Hopen.
  Exists mm_seen_values_15 mm_parents_16 mm_stack_17
    (replace_Znth(top-1)(r+1)mm_steps_18)mm_finished_19.
  entailer!;nia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_22:algoveri_max_matching_entail_wit_22.
Proof.
  unfold algoveri_max_matching_entail_wit_22;right;intros.
  destruct PreH21 as[[Hnegative Hmax]|[Hvalid[path Hpath]]];[lia|].
  Exists path;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_23:algoveri_max_matching_entail_wit_23.
Proof.
  unfold algoveri_max_matching_entail_wit_23;right;intros.
  pose proof PreH17 as[Hmatrix[Hmax[Ha Hcount]]].
  pose proof(augment_initial _ _ _ _ _ _ _ _ Ha PreH20)as Hinit.
  Exists mm_path_36 (@nil Edge);entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_25:algoveri_max_matching_entail_wit_25.
Proof.
  unfold algoveri_max_matching_entail_wit_25;left;intros.
  prop_apply(IntArray.full_Zlength parent_right right_size_pre mm_parents_35);Intros.
  assert(Hlen:Zlength mm_parents_35=right_size_pre)by assumption.
  assert(Hdefault:Znth r mm_parents_35 0=Znth r mm_parents_35(-1))by(apply Znth_indep;lia).
  assert(Hscan:ScanState(GraphEdges us vs)left right_size_pre mm_old_9 mm_path_36 mm_pending_37
    mm_done_38 mm_parents_35 mm_values_39 r(Znth r mm_parents_35(-1))0(-1)).
  { unfold ScanState;split;[exact PreH20|split;[exact PreH23|split;[exact PreH24|apply scan_initial]]]. }
  rewrite Hdefault;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_26_1:algoveri_max_matching_entail_wit_26_1.
Proof.
  unfold algoveri_max_matching_entail_wit_26_1;right;intros.
  destruct PreH28 as[Ha[Hx[Hu Hs]]].
  assert(Hstep:ScannedTarget(BeforeRight mm_pending_37)(old_r+1)old_r).
  { eapply scan_hit;eauto;lia. }
  assert(Hnew:ScanState(GraphEdges us vs)left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37
    mm_done_38 mm_parents_35 mm_values_39 r_2 x(old_r+1)old_r).
  { unfold ScanState;auto. }
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_26_2:algoveri_max_matching_entail_wit_26_2.
Proof.
  unfold algoveri_max_matching_entail_wit_26_2;right;intros.
  destruct PreH28 as[Ha[Hx[Hu Hs]]].
  assert(Hstep:ScannedTarget(BeforeRight mm_pending_37)(old_r+1)next_r).
  { eapply scan_miss;eauto;lia. }
  assert(Hnew:ScanState(GraphEdges us vs)left_2 right_size_pre mm_old_9 mm_path_36 mm_pending_37
    mm_done_38 mm_parents_35 mm_values_39 r_2 x(old_r+1)next_r).
  { unfold ScanState;auto. }
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_27:algoveri_max_matching_entail_wit_27.
Proof.
  unfold algoveri_max_matching_entail_wit_27;right;intros.
  destruct PreH27 as[Ha[Hx[Hu Hs]]].
  assert(old_r=right_size_pre)by lia;subst old_r.
  assert(Htarget:next_r=BeforeRight mm_pending_37).
  { exact(scan_complete right_size_pre mm_values_39 x(BeforeRight mm_pending_37)next_r ltac:(lia) Hu Hs). }
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_30_1:algoveri_max_matching_entail_wit_30_1.
Proof.
  unfold algoveri_max_matching_entail_wit_30_1;right;intros.
  apply IntArray.full_to_undef_full.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_30_2:algoveri_max_matching_entail_wit_30_2.
Proof.
  unfold algoveri_max_matching_entail_wit_30_2;right;intros.
  destruct PreH21 as[[Hnegative Hmax]|[Hvalid Hpath]];[|unfold Vertex in Hvalid;lia].
  pose proof(outer_advance_failed _ _ _ _ _ _ _ _ _ PreH18 Hmax)as Houter.
  sep_apply(IntArray.full_to_undef_full parent_right right_size_pre mm_parents_35);entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_31:algoveri_max_matching_entail_wit_31.
Proof.
  unfold algoveri_max_matching_entail_wit_31;right;intros.
  pose proof(outer_build _ _ _ _ _ _ _ _ PreH12 PreH17)as Hbuilt.
  Exists mm_matrix_41;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_32:algoveri_max_matching_entail_wit_32.
Proof.
  unfold algoveri_max_matching_entail_wit_32;right;intros.
  assert(left=left_size_pre)by lia;subst left.
  pose proof(outer_answer _ _ _ _ _ _ _ PreH14)as Hanswer.
  sep_apply(IntArray.full_to_undef_full adj(left_size_pre*right_size_pre)mm_matrix_5).
  sep_apply(IntArray.full_to_undef_full match_r right_size_pre mm_values_6).
  entailer!.
Qed.

Print Assumptions proof_of_algoveri_max_matching_entail_wit_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_3.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_4.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_5.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_6.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_7.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_8.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_9.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_10.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_11.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_12.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_13.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_14.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_15.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_16.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_22.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_23.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_25.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_26_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_26_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_27.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_30_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_30_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_31.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_32.
