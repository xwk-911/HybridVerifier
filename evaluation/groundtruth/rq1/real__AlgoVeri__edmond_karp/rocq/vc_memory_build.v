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

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_2:algoveri_edmond_karp_partial_solve_wit_2.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_2;intros;sep_apply(IntArray.full_split_to_missing_i u_pre i m_pre us 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_2.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_3:algoveri_edmond_karp_partial_solve_wit_3.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_3;intros;sep_apply(IntArray.full_split_to_missing_i v_pre i m_pre vs 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_3.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_4:algoveri_edmond_karp_partial_solve_wit_4.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_4;intros;sep_apply(Int64Array.full_split_to_missing_i cap (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) (n_pre * n_pre ) ek_matrix_2 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_4.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_5:algoveri_edmond_karp_partial_solve_wit_5.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_5;intros;sep_apply(IntArray.full_split_to_missing_i c_pre i m_pre cs 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_5.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_6:algoveri_edmond_karp_partial_solve_wit_6.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_6;intros;sep_apply(Int64Array.full_split_to_missing_i cap (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) (n_pre * n_pre ) ek_matrix_2 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_6.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_9:algoveri_edmond_karp_partial_solve_wit_9.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_9;intros;rewrite(IntArray.undef_seg_unfold par i n_pre)by lia;subst;entailer!. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_9.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_10:algoveri_edmond_karp_partial_solve_wit_10.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_10;intros;sep_apply(IntArray.undef_seg_split_to_undef_missing_i q 0 qt n_pre ltac:(lia));subst;entailer!. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_10.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_11:algoveri_edmond_karp_partial_solve_wit_11.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_11;intros;sep_apply(IntArray.full_split_to_missing_i par s_pre n_pre (Unseen (n_pre)) 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_11.
