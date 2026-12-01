Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas search_array_lemmas path_array_lemmas path_index_lemmas augment_array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_algoveri_edmond_karp_entail_wit_25:algoveri_edmond_karp_entail_wit_25.
Proof.
 unfold algoveri_edmond_karp_entail_wit_25;right;intros;subst y.
 pose proof(augment_done n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug ek_current_13 PreH12 PreH13 ltac:(lia)PreH24)as Houter.
 pose proof(proj1(proj2 Houter))as Hrange;entailer!.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_25.

Lemma proof_of_algoveri_edmond_karp_entail_wit_24:algoveri_edmond_karp_entail_wit_24.
Proof.
 unfold algoveri_edmond_karp_entail_wit_24;left;intros.
 prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
 pose proof(parent_default n_pre ek_parents_11 y H ltac:(unfold Vertex;lia))as Hsame.
 pose proof(half_step n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow_2 aug_2 ek_current_14 y PreH11 ltac:(lia)PreH29 PreH21)as Hstep.
 unfold MatrixOf in Hstep;rewrite <-Hsame in Hstep.
 Exists(replace_Znth(y*n_pre+Znth y ek_parents_11 0)
  (Znth(y*n_pre+Znth y ek_parents_11 0)ek_current_14 0+aug_2)ek_current_14)aug_2 0 0 flow_2.
 unfold ParentOf in Hsame;entailer!;lia.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_24.
