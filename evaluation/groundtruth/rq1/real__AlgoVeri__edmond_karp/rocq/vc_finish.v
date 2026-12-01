Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib array_lemmas search_array_lemmas.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma erase_int_prefix ptr used total values:0<=used<=total->
 IntArray.full ptr used values **IntArray.undef_seg ptr used total|--IntArray.undef_full ptr total.
Proof.
 intro Hbound;sep_apply(IntArray.full_to_undef_full ptr used values).
 sep_apply(IntArray.undef_full_to_undef_seg ptr used).
 sep_apply(IntArray.undef_seg_merge_to_undef_full ptr 0 used total Hbound).
 rewrite Z.mul_0_l,Z.add_0_r,Z.sub_0_r;entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_16:algoveri_edmond_karp_entail_wit_16.
Proof.
 unfold algoveri_edmond_karp_entail_wit_16;right;intros.
 prop_apply(IntArray.full_Zlength q qt ek_queue_12);Intros.
 pose proof(search_failure_answer n_pre s_pre t_pre us vs cs ek_base_4 ek_parents_11 ek_queue_12 h flow
  PreH12 PreH15 PreH20 ltac:(lia)PreH1)as Hanswer.
 sep_apply(Int64Array.full_to_undef_full cap(n_pre*n_pre)ek_base_4).
 sep_apply(IntArray.full_to_undef_full par n_pre ek_parents_11).
 sep_apply(erase_int_prefix q qt n_pre ek_queue_12 ltac:(lia)).
 unfold Freeable;destruct(Z.eq_dec 8 4);[lia|];destruct(Z.eq_dec 4 4);[|lia];entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_26:algoveri_edmond_karp_entail_wit_26.
Proof.
 unfold algoveri_edmond_karp_entail_wit_26;right;intros.
 sep_apply(IntArray.full_to_undef_full par n_pre ek_parents_11).
 sep_apply(erase_int_prefix q qt n_pre ek_queue_12 ltac:(lia)).
 unfold Freeable;destruct(Z.eq_dec 4 4);[|lia];entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_27:algoveri_edmond_karp_entail_wit_27.
Proof.
 unfold algoveri_edmond_karp_entail_wit_27;right;intros;Exists ek_current_15 flow_2;entailer!.
Qed.
Lemma proof_of_algoveri_edmond_karp_entail_wit_28:algoveri_edmond_karp_entail_wit_28.
Proof. unfold algoveri_edmond_karp_entail_wit_28;intros;entailer!. Qed.

Print Assumptions erase_int_prefix.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_16.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_26.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_27.
Print Assumptions proof_of_algoveri_edmond_karp_entail_wit_28.
