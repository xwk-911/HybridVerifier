Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas search_array_lemmas path_array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_algoveri_edmond_karp_entail_wit_17_1:algoveri_edmond_karp_entail_wit_17_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_17_1;intros;Left.
 pose proof(minimum_initial n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 h ltac:(lia)PreH20
  ltac:(unfold Vertex;lia)ltac:(lia))as Hmin.
 entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_17_2:algoveri_edmond_karp_entail_wit_17_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_17_2;intros;Right.
 pose proof(minimum_initial n_pre s_pre t_pre ek_base_4 ek_parents_11 ek_queue_12 h_2 ltac:(lia)PreH20
  ltac:(unfold Vertex;lia)ltac:(lia))as Hmin.
 entailer!;lia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_21:algoveri_edmond_karp_entail_wit_21.
Proof.
 unfold algoveri_edmond_karp_entail_wit_21;right;intros.
 pose proof(augment_initial n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug PreH14 PreH21)as Haug.
 entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_23:algoveri_edmond_karp_entail_wit_23.
Proof.
 unfold algoveri_edmond_karp_entail_wit_23;left;intros.
 prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros.
 pose proof(parent_default n_pre ek_parents_11 y H ltac:(unfold Vertex;lia))as Hsame.
 assert(Hhalf:HalfState n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 flow aug
  (replace_Znth(Znth y ek_parents_11 0*n_pre+y)
    (Znth(Znth y ek_parents_11 0*n_pre+y)ek_current_13 0-aug)ek_current_13)y).
 { exists ek_current_13;split;[exact PreH30|unfold MatrixOf;rewrite <-Hsame;reflexivity]. }
 Exists(replace_Znth(Znth y ek_parents_11 0*n_pre+y)
    (Znth(Znth y ek_parents_11 0*n_pre+y)ek_current_13 0-aug)ek_current_13).
 entailer!.
Qed.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_17_1.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_17_2.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_21.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_23.
