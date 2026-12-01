Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import helper_lib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i IntArray.undef_full IntArray.undef_seg.
Local Opaque Int64Array.full Int64Array.missing_i Int64Array.undef_full Int64Array.undef_seg.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_28:algoveri_edmond_karp_partial_solve_wit_28.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_28;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_28.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_29:algoveri_edmond_karp_partial_solve_wit_29.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_29;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) (n_pre * n_pre ) ek_current_13 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_29.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_30:algoveri_edmond_karp_partial_solve_wit_30.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_30;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) (n_pre * n_pre ) ek_current_13 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_30.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_31:algoveri_edmond_karp_partial_solve_wit_31.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_31;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_31.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_32:algoveri_edmond_karp_partial_solve_wit_32.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_32;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap ((y * n_pre ) + (Znth y ek_parents_11 0) ) (n_pre * n_pre ) ek_current_14 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_32.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_33:algoveri_edmond_karp_partial_solve_wit_33.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_33;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap ((y * n_pre ) + (Znth y ek_parents_11 0) ) (n_pre * n_pre ) ek_current_14 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_33.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_34:algoveri_edmond_karp_partial_solve_wit_34.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_34;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_34.
