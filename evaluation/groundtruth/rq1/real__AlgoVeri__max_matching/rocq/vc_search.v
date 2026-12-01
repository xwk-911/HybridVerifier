Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import
  helper_lib array_lemmas search_array_lemmas search_next search_finish search_pop search_discover heap_support.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope list_scope.

Lemma proof_of_algoveri_max_matching_entail_wit_18_1:algoveri_max_matching_entail_wit_18_1.
Proof.
  unfold algoveri_max_matching_entail_wit_18_1;right;intros.
  pose proof PreH18 as[Hmatrix Hrest].
  assert(Hr:Vertex right_size_pre r)by(unfold Vertex;lia).
  assert(Habsent:~In(x,r)(GraphEdges us vs)).
  { eapply matrix_zero_absent;[exact Hmatrix|unfold Vertex;lia|exact Hr|exact PreH1]. }
  pose proof(row_skip _ _ _ _ _ _ _ _ _ _ _ PreH32 Hr(or_introl Habsent))as Hrow.
  destruct(search_top_values _ _ _ _ _ _ _ _ _ _ _ PreH33 PreH34 ltac:(lia))as[Hstack Hnext].
  Exists mm_finished_24 top_2 left_2 result_2;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_18_2:algoveri_max_matching_entail_wit_18_2.
Proof.
  unfold algoveri_max_matching_entail_wit_18_2;right;intros.
  assert(Hr:Vertex right_size_pre r)by(unfold Vertex;lia).
  pose proof PreH33 as[[Hstate Hbounds]Hlast].
  assert(Hseen:In r(SeenRights right_size_pre mm_seen_values_20)).
  { eapply search_seen_nonzero;[exact Hstate|exact Hr|exact PreH1]. }
  pose proof(row_skip _ _ _ _ _ _ _ _ _ _ _ PreH33 Hr(or_intror Hseen))as Hrow.
  destruct(search_top_values _ _ _ _ _ _ _ _ _ _ _ PreH34 PreH35 ltac:(lia))as[Hstack Hnext].
  Exists mm_finished_24 top_2 left_2 result_2;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_19_1:algoveri_max_matching_entail_wit_19_1.
Proof.
  unfold algoveri_max_matching_entail_wit_19_1;right;intros.
  assert(r=right_size_pre)by lia;subst r.
  match goal with
  | H:RowState ?edges ?root ?right ?old ?seen ?parents ?stack ?next ?finished ?x ?right |- _ =>
    pose proof H as[Hcore Hbounds];
    assert(Hresult:RowResult edges root right old seen parents stack next finished x 0(-1))
      by(unfold RowResult;split;[exact Hcore|tauto]);
    Exists finished
  end.
  entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_19_3:algoveri_max_matching_entail_wit_19_3.
Proof.
  unfold algoveri_max_matching_entail_wit_19_3;right;intros.
  pose proof PreH17 as[Hmatrix[Hmax[[Hlength Hlookup]Hcount]]].
  pose proof(Hlookup r ltac:(unfold Vertex;lia))as Hmate.
  pose proof PreH32 as[Hnew Hbounds].
  assert(Hresult:RowResult(GraphEdges us vs)left right_size_pre mm_old_9 mm_seen_values_25 mm_parents_26
    (mm_stack_27++[Znth r mm_base_values_8 0])(mm_steps_28++[0])mm_finished_29 x 1(-1)).
  { unfold RowResult;rewrite Hmate;split;[exact Hnew|intros[Hbad _];lia]. }
  Exists mm_finished_29;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_20_2:algoveri_max_matching_entail_wit_20_2.
Proof.
  unfold algoveri_max_matching_entail_wit_20_2;right;intros.
  pose proof PreH27 as[Hstate Hbounds].
  Exists mm_finished_34 left_2 result_2;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_20_3:algoveri_max_matching_entail_wit_20_3.
Proof.
  unfold algoveri_max_matching_entail_wit_20_3;right;intros.
  pose proof PreH28 as[Hstate Hbounds].
  Exists mm_finished_34 left_2 result_2;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_21_1:algoveri_max_matching_entail_wit_21_1.
Proof.
  unfold algoveri_max_matching_entail_wit_21_1;right;intros.
  prop_apply(IntArray.full_Zlength stack_left top mm_stack_12);Intros.
  assert(Hnil:mm_stack_12=[])by(apply zero_length_nil;lia).
  pose proof PreH18 as[Hmatrix[Hmax Hrest]].
  pose proof(inputs_graph_wf _ _ _ _ PreH13)as Hwf.
  pose proof(search_stopped(GraphEdges us vs)left_size_pre left right_size_pre mm_old_9
    mm_seen_values_10 mm_parents_11 mm_stack_12 mm_steps_13 mm_finished_14 augment_right
    ltac:(lia)Hwf Hmax PreH23(or_introl Hnil))as Hexit.
  sep_apply(IntArray.full_to_undef_full seen right_size_pre mm_seen_values_10).
  sep_apply(initialized_prefix_to_undef stack_left top left_size_pre mm_stack_12 ltac:(lia)).
  sep_apply(initialized_prefix_to_undef stack_next top left_size_pre mm_steps_13 ltac:(lia)).
  entailer!.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_21_2:algoveri_max_matching_entail_wit_21_2.
Proof.
  unfold algoveri_max_matching_entail_wit_21_2;right;intros.
  destruct(search_success _ _ _ _ _ _ _ _ _ _ PreH24 ltac:(lia))as[Hrange[Hmate[path Hpath]]].
  assert(Hexit:SearchExit(GraphEdges us vs)left right_size_pre mm_old_9 mm_parents_11 augment_right)
    by(right;split;[exact Hrange|exists path;exact Hpath]).
  sep_apply(IntArray.full_to_undef_full seen right_size_pre mm_seen_values_10).
  sep_apply(initialized_prefix_to_undef stack_left top left_size_pre mm_stack_12 ltac:(lia)).
  sep_apply(initialized_prefix_to_undef stack_next top left_size_pre mm_steps_13 ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_algoveri_max_matching_entail_wit_20_1:algoveri_max_matching_entail_wit_20_1.
Proof.
  unfold algoveri_max_matching_entail_wit_20_1;right;intros.
  prop_apply(IntArray.full_Zlength stack_left top_2 mm_stack_32);Intros.
  prop_apply(IntArray.full_Zlength stack_next top_2 mm_steps_33);Intros.
  subst advanced.
  pose proof PreH28 as[Hstate Hrow].
  destruct(Hrow(conj eq_refl PreH1))as[Hpositive[Hx Hr]].
  pose proof(row_pop _ _ _ _ _ _ _ _ _ _ _ PreH28 PreH1)as Hpop.
  rewrite H,H0 in Hpop.
  sep_apply(initialized_prefix_shrink stack_left top_2 left_size_pre mm_stack_32(top_2-1)ltac:(lia)ltac:(lia)).
  sep_apply(initialized_prefix_shrink stack_next top_2 left_size_pre mm_steps_33(top_2-1)ltac:(lia)ltac:(lia)).
  Exists(sublist 0(top_2-1)mm_stack_32)(sublist 0(top_2-1)mm_steps_33)(x::mm_finished_34)left_2 result_2.
  entailer!;lia.
Qed.

Lemma proof_of_algoveri_max_matching_entail_wit_19_2:algoveri_max_matching_entail_wit_19_2.
Proof.
  unfold algoveri_max_matching_entail_wit_19_2;right;intros.
  pose proof PreH20 as[Hmatrix[Hmax[[Hlen Hlookup]Hcount]]].
  assert(Hr:Vertex right_size_pre r)by(unfold Vertex;lia).
  pose proof(Hlookup r Hr)as Hmate.
  assert(Hedge:In(x,r)(GraphEdges us vs)).
  { eapply matrix_nonzero_present;[exact Hmatrix|unfold Vertex;lia|exact Hr|exact PreH3]. }
  pose proof(discover_free _ _ _ _ _ _ _ _ _ _ _ PreH34(proj1 Hmax)Hr Hedge PreH2 ltac:(lia))as Hresult.
  Exists mm_finished_24;entailer!;lia.
Qed.
Lemma proof_of_algoveri_max_matching_entail_wit_17:algoveri_max_matching_entail_wit_17.
Proof.
  unfold algoveri_max_matching_entail_wit_17;left;intros.
  prop_apply(IntArray.full_Zlength stack_left top mm_stack_22);Intros.
  pose proof PreH20 as[Hmatrix[Hmax[[Hlen Hlookup]Hcount]]].
  assert(Hr:Vertex right_size_pre r)by(unfold Vertex;lia).
  pose proof(Hlookup r Hr)as Hmate.
  assert(Hedge:In(x,r)(GraphEdges us vs)).
  { eapply matrix_nonzero_present;[exact Hmatrix|unfold Vertex;lia|exact Hr|exact PreH3]. }
  destruct(discover_matched _ _ _ _ _ _ _ _ _ _ _ PreH34(proj1 Hmax)PreH16 Hr Hedge PreH2 ltac:(lia))as[Hpush[Hroom Hvalid]].
  unfold Vertex in Hvalid.
  Exists(replace_Znth r 1 mm_seen_values_20)(replace_Znth r x mm_parents_21)mm_stack_22 mm_steps_23 mm_finished_24.
  entailer!;lia.
Qed.

Print Assumptions proof_of_algoveri_max_matching_entail_wit_18_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_18_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_19_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_19_3.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_20_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_20_3.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_21_1.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_21_2.

Print Assumptions proof_of_algoveri_max_matching_entail_wit_20_1.

Print Assumptions proof_of_algoveri_max_matching_entail_wit_19_2.
Print Assumptions proof_of_algoveri_max_matching_entail_wit_17.
