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

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_12:algoveri_edmond_karp_partial_solve_wit_12.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_12;intros;sep_apply(IntArray.full_split_to_missing_i par t_pre n_pre ek_parents_5 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_12.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_13:algoveri_edmond_karp_partial_solve_wit_13.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_13;intros;sep_apply(IntArray.full_split_to_missing_i q h qt ek_queue_6 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_13.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_14:algoveri_edmond_karp_partial_solve_wit_14.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_14;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_7 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_14.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_15:algoveri_edmond_karp_partial_solve_wit_15.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_15;intros;sep_apply(Int64Array.full_split_to_missing_i cap ((x * n_pre ) + y ) (n_pre * n_pre ) ek_base_4 0 ltac:(nia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_15.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_16:algoveri_edmond_karp_partial_solve_wit_16.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_16;intros;sep_apply(IntArray.full_split_to_missing_i par y n_pre ek_parents_7 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_16.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_17:algoveri_edmond_karp_partial_solve_wit_17.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_17;intros;rewrite(IntArray.undef_seg_unfold q qt n_pre)by lia;subst;entailer!. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_17.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_18:algoveri_edmond_karp_partial_solve_wit_18.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_18;intros;sep_apply(IntArray.full_split_to_missing_i par t_pre n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_18.

Lemma proof_of_algoveri_edmond_karp_partial_solve_wit_19:algoveri_edmond_karp_partial_solve_wit_19.
Proof. unfold algoveri_edmond_karp_partial_solve_wit_19;intros;sep_apply(IntArray.full_split_to_missing_i par t_pre n_pre ek_parents_11 0 ltac:(lia));subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Print Assumptions proof_of_algoveri_edmond_karp_partial_solve_wit_19.
