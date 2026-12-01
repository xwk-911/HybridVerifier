Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas search_array_lemmas path_array_lemmas path_index_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_algoveri_edmond_karp_entail_wit_18_1:algoveri_edmond_karp_entail_wit_18_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_18_1;right;intros.
 destruct(minimum_cursor n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH24 PreH1)as[Hy[Hp[Hne Hpos]]].
 unfold Vertex,ParentOf in *;entailer!;nia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_18_1.

Lemma proof_of_algoveri_edmond_karp_entail_wit_18_2:algoveri_edmond_karp_entail_wit_18_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_18_2;right;intros.
 destruct(minimum_cursor n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH24 PreH1)as[Hy[Hp[Hne Hpos]]].
 unfold Vertex,ParentOf in *;entailer!;nia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_18_2.

Lemma proof_of_algoveri_edmond_karp_entail_wit_19_1:algoveri_edmond_karp_entail_wit_19_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_19_1;right;intros.
 subst y.
 destruct(minimum_done n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ltac:(lia)PreH8(proj1 PreH15)PreH24)as[Hready Haug].
 entailer!;lia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_19_1.

Lemma proof_of_algoveri_edmond_karp_entail_wit_19_2:algoveri_edmond_karp_entail_wit_19_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_19_2;right;intros.
 subst y.
 destruct(minimum_done n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 aug ltac:(lia)PreH8(proj1 PreH15)PreH24)as[Hready Haug].
 entailer!;lia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_19_2.

Lemma proof_of_algoveri_edmond_karp_entail_wit_22:algoveri_edmond_karp_entail_wit_22.
Proof.
 unfold algoveri_edmond_karp_entail_wit_22;right;intros.
 destruct(augment_cursor n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 y ltac:(lia)PreH24 PreH1)as[Hy[Hp Hne]].
 unfold Vertex,ParentOf in *;entailer!;nia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_22.

Lemma proof_of_algoveri_edmond_karp_entail_wit_20_1:algoveri_edmond_karp_entail_wit_20_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_20_1;intros;Left.
 prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
 pose proof(parent_default n_pre ek_parents_11 y H ltac:(unfold Vertex;lia))as Hsame.
 destruct(minimum_cursor n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH22 ltac:(lia))as[Hy[Hp[Hne Hpositive]]].
 pose proof(minimum_step n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug PreH22 ltac:(lia))as Hstep.
 pose proof(forest_search_zero n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 ltac:(lia)H(proj1 PreH22))as Hsearch.
 pose proof(minimum_sink_parent n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH22 ltac:(unfold Vertex;lia))as Hsink.
 pose proof(parent_default n_pre ek_parents_11 t_pre H ltac:(unfold Vertex;lia))as Htsame.
 destruct(proj1 PreH15)as[Hmatrixlen Hmatrixbounds].
 assert(Hindex:0<=ParentOf ek_parents_11 y*n_pre+y<Zlength ek_base_4).
 { rewrite Hmatrixlen;apply matrix_index;assumption. }
 pose proof(forall_nth _ _ (ParentOf ek_parents_11 y*n_pre+y)0 Hmatrixbounds Hindex)as Hedge;cbv beta in Hedge.
 unfold MatrixOf in Hstep,Hpositive;rewrite <-Hsame in Hstep,Hpositive,Hindex,Hedge.
 rewrite Z.min_r in Hstep by lia.
 Exists flow_2 0 0.
 unfold Vertex in Hy,Hp;rewrite <-Hsame in Hp.
 entailer!;unfold Int64.max_signed in *;lia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_20_1.

Lemma proof_of_algoveri_edmond_karp_entail_wit_20_2:algoveri_edmond_karp_entail_wit_20_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_20_2;intros;Left.
 prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
 pose proof(parent_default n_pre ek_parents_11 y H ltac:(unfold Vertex;lia))as Hsame.
 destruct(minimum_cursor n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH22 ltac:(lia))as[Hy[Hp[Hne Hpositive]]].
 pose proof(minimum_step n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug PreH22 ltac:(lia))as Hstep.
 pose proof(forest_search_zero n_pre s_pre ek_base_4 ek_parents_11 ek_queue_12 ltac:(lia)H(proj1 PreH22))as Hsearch.
 pose proof(minimum_sink_parent n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 y aug ltac:(lia)PreH22 ltac:(unfold Vertex;lia))as Hsink.
 pose proof(parent_default n_pre ek_parents_11 t_pre H ltac:(unfold Vertex;lia))as Htsame.
 destruct(proj1 PreH15)as[Hmatrixlen Hmatrixbounds].
 assert(Hindex:0<=ParentOf ek_parents_11 y*n_pre+y<Zlength ek_base_4).
 { rewrite Hmatrixlen;apply matrix_index;assumption. }
 pose proof(forall_nth _ _ (ParentOf ek_parents_11 y*n_pre+y)0 Hmatrixbounds Hindex)as Hedge;cbv beta in Hedge.
 unfold MatrixOf in Hstep,Hpositive;rewrite <-Hsame in Hstep,Hpositive,Hindex,Hedge.
 rewrite Z.min_l in Hstep by lia.
 Exists flow_2 0 0.
 unfold Vertex in Hy,Hp;rewrite <-Hsame in Hp.
 entailer!;unfold Int64.max_signed in *;lia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_20_2.
