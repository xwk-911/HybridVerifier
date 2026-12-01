Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_algoveri_edmond_karp_entail_wit_1:algoveri_edmond_karp_entail_wit_1.
Proof.
 unfold algoveri_edmond_karp_entail_wit_1;right;intros.
 pose proof(build_initial n_pre us vs cs ltac:(lia));entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_2:algoveri_edmond_karp_entail_wit_2.
Proof.
 unfold algoveri_edmond_karp_entail_wit_2;right;intros.
 destruct(input_edge_bounds n_pre s_pre t_pre us vs cs i PreH12 ltac:(lia))as[Hu[Hv Hc]].
 unfold Vertex in Hu,Hv;entailer!;nia.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_3:algoveri_edmond_karp_entail_wit_3.
Proof.
 unfold algoveri_edmond_karp_entail_wit_3;right;intros.
 pose proof(build_step n_pre s_pre t_pre us vs cs i ek_matrix_2 PreH11 ltac:(lia)PreH23);entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_4:algoveri_edmond_karp_entail_wit_4.
Proof.
 unfold algoveri_edmond_karp_entail_wit_4;right;intros.
 assert(Hi:i=Zlength us)by lia;rewrite Hi in PreH16.
 pose proof(outer_initial _ _ _ _ _ _ _ PreH12 PreH16);entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_5:algoveri_edmond_karp_entail_wit_5.
Proof. unfold algoveri_edmond_karp_entail_wit_5;intros;Exists ek_base_3;entailer!. Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_6:algoveri_edmond_karp_entail_wit_6.
Proof. unfold algoveri_edmond_karp_entail_wit_6;right;intros;unfold Unseen;entailer!. Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_7:algoveri_edmond_karp_entail_wit_7.
Proof. unfold algoveri_edmond_karp_entail_wit_7;right;intros;rewrite unseen_step by lia;entailer!. Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_8:algoveri_edmond_karp_entail_wit_8.
Proof. unfold algoveri_edmond_karp_entail_wit_8;right;intros;assert(i=n_pre)by lia;subst i;entailer!. Qed.

Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_1.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_2.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_3.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_4.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_5.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_6.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_7.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_8.
