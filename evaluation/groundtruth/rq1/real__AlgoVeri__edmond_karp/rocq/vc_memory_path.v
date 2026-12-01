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

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_22:algoveri_edmond_karp_partial_solve_wit_22.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_22;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_22.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_23:algoveri_edmond_karp_partial_solve_wit_23.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_23;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) (n_pre * n_pre ) ek_base_4 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_23.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_24:algoveri_edmond_karp_partial_solve_wit_24.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_24;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_24.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_25:algoveri_edmond_karp_partial_solve_wit_25.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_25;intros;prop_apply(IntArray.full_Zlength par n_pre ek_parents_11);Intros;assert(Hsame:Znth y ek_parents_11 0=Znth y ek_parents_11(-1))by(apply Znth_indep;lia);sep_apply(Int64Array.full_split_to_missing_i cap (((Znth y ek_parents_11 0) * n_pre ) + y ) (n_pre * n_pre ) ek_base_4 0 ltac:(rewrite Hsame;lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_25.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_26:algoveri_edmond_karp_partial_solve_wit_26.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_26;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_26.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_27:algoveri_edmond_karp_partial_solve_wit_27.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_27;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_27.
