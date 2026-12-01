Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas search_array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope list_scope.

Lemma proof_of_algoveri_edmond_karp_entail_wit_9:algoveri_edmond_karp_entail_wit_9.
Proof.
 unfold algoveri_edmond_karp_entail_wit_9;right;intros.
 pose proof(search_initial n_pre s_pre ek_base_4 ltac:(lia)ltac:(unfold Vertex;lia))as Hinitial.
 entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_10:algoveri_edmond_karp_entail_wit_10.
Proof.
 unfold algoveri_edmond_karp_entail_wit_10;left;intros.
 prop_apply(IntArray.full_Zlength q qt ek_queue_6);Intros.
 pose proof(search_queue_vertex n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h h ltac:(lia)PreH21 ltac:(lia))as Hv.
 unfold Vertex in Hv;entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_11:algoveri_edmond_karp_entail_wit_11.
Proof.
 unfold algoveri_edmond_karp_entail_wit_11;left;intros.
 prop_apply(IntArray.full_Zlength q qt ek_queue_6);Intros.
 pose proof(search_row_start n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h PreH20 ltac:(lia))as Hrow.
 pose proof(snapshot_intro n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 h PreH20 ltac:(lia))as Hsnapshot.
 Exists ek_parents_5 ek_queue_6;entailer!;nia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_12:algoveri_edmond_karp_entail_wit_12.
Proof.
 unfold algoveri_edmond_karp_entail_wit_12;left;intros.
 prop_apply(IntArray.full_Zlength q qt ek_queue_8);Intros.
 destruct(row_discover n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h x y ltac:(lia)PreH29
  ltac:(unfold Vertex;lia)ltac:(lia)ltac:(unfold MatrixOf;lia))as[Hpush Hroom].
 Exists(replace_Znth y x ek_parents_7)ek_queue_8;entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_13:algoveri_edmond_karp_entail_wit_13.
Proof.
 unfold algoveri_edmond_karp_entail_wit_13;right;intros.
 assert(y=n_pre)by lia;subst y.
 pose proof(row_finished n_pre s_pre ek_base_4 ek_parents_7 ek_queue_8 h_2 x ltac:(lia)PreH27)as Hsearch.
 Exists flow_2;entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_14_1:algoveri_edmond_karp_entail_wit_14_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_14_1;right;intros.
 destruct(snapshot_witness n_pre s_pre ek_base_4 ek_parents_5 ek_queue_6 ltac:(lia)PreH28)
  as[oldhead[oldcount[Hsearch[Hhead[Hcount Hv]]]]].
 pose proof PreH27 as Hrow;unfold PushReady in Hrow;unfold Vertex in Hv.
 Exists flow_2 oldcount oldhead;entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_14_2:algoveri_edmond_karp_entail_wit_14_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_14_2;right;intros.
 assert(Hskip:0<=Znth y ek_parents_7_2 0\/MatrixOf n_pre ek_base_4 x y<=0)by(left;lia).
 pose proof(row_skip n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y ltac:(lia)PreH28
  ltac:(unfold Vertex;lia)Hskip)as Hrow.
 entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_14_3:algoveri_edmond_karp_entail_wit_14_3.
Proof.
 unfold algoveri_edmond_karp_entail_wit_14_3;right;intros.
 assert(Hskip:0<=Znth y ek_parents_7_2 0\/MatrixOf n_pre ek_base_4 x y<=0)by(right;unfold MatrixOf;lia).
 pose proof(row_skip n_pre s_pre ek_base_4 ek_parents_7_2 ek_queue_8_2 h_2 x y ltac:(lia)PreH29
  ltac:(unfold Vertex;lia)Hskip)as Hrow.
 entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_15_1:algoveri_edmond_karp_entail_wit_15_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_15_1;intros;Left.
 Exists ek_parents_5 ek_queue_6;entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_15_2:algoveri_edmond_karp_entail_wit_15_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_15_2;intros.
 pose proof PreH21 as[Hlen Hrest].
 pose proof(parent_default n_pre ek_parents_5 t_pre Hlen ltac:(unfold Vertex;lia))as Hsame;unfold ParentOf in Hsame.
 Exists ek_parents_5 ek_queue_6;entailer!;lia.
Qed.

Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_9.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_10.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_11.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_12.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_13.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_14_1.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_14_2.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_14_3.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_15_1.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_15_2.
