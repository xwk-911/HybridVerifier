Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Strings.String Coq.Strings.Ascii Coq.Lists.List.
Require Import Coq.Classes.RelationClasses Coq.Classes.Morphisms Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq Require Import spec_lib helper_lib.
From PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i IntArray.undef_full IntArray.undef_seg.




Lemma proof_of_algoveri_bipartite_check_safety_wit_1 : algoveri_bipartite_check_safety_wit_1.
Proof. unfold algoveri_bipartite_check_safety_wit_1; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_2 : algoveri_bipartite_check_safety_wit_2.
Proof. unfold algoveri_bipartite_check_safety_wit_2; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_3 : algoveri_bipartite_check_safety_wit_3.
Proof. unfold algoveri_bipartite_check_safety_wit_3; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_4 : algoveri_bipartite_check_safety_wit_4.
Proof. unfold algoveri_bipartite_check_safety_wit_4; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_5 : algoveri_bipartite_check_safety_wit_5.
Proof. unfold algoveri_bipartite_check_safety_wit_5; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_6 : algoveri_bipartite_check_safety_wit_6.
Proof. unfold algoveri_bipartite_check_safety_wit_6; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_7 : algoveri_bipartite_check_safety_wit_7.
Proof. unfold algoveri_bipartite_check_safety_wit_7; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_8 : algoveri_bipartite_check_safety_wit_8.
Proof. unfold algoveri_bipartite_check_safety_wit_8; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_9 : algoveri_bipartite_check_safety_wit_9.
Proof. unfold algoveri_bipartite_check_safety_wit_9; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_10 : algoveri_bipartite_check_safety_wit_10.
Proof. unfold algoveri_bipartite_check_safety_wit_10; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hu:0<=Znth i us 0*n_pre<=2147483647)by nia. assert(Hv:0<=Znth i vs 0*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_11 : algoveri_bipartite_check_safety_wit_11.
Proof. unfold algoveri_bipartite_check_safety_wit_11; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hu:0<=Znth i us 0*n_pre<=2147483647)by nia. assert(Hv:0<=Znth i vs 0*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_12 : algoveri_bipartite_check_safety_wit_12.
Proof. unfold algoveri_bipartite_check_safety_wit_12; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_13 : algoveri_bipartite_check_safety_wit_13.
Proof. unfold algoveri_bipartite_check_safety_wit_13; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hu:0<=Znth i us 0*n_pre<=2147483647)by nia. assert(Hv:0<=Znth i vs 0*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_14 : algoveri_bipartite_check_safety_wit_14.
Proof. unfold algoveri_bipartite_check_safety_wit_14; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hu:0<=Znth i us 0*n_pre<=2147483647)by nia. assert(Hv:0<=Znth i vs 0*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_15 : algoveri_bipartite_check_safety_wit_15.
Proof. unfold algoveri_bipartite_check_safety_wit_15; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_16 : algoveri_bipartite_check_safety_wit_16.
Proof. unfold algoveri_bipartite_check_safety_wit_16; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_17 : algoveri_bipartite_check_safety_wit_17.
Proof. unfold algoveri_bipartite_check_safety_wit_17; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_18 : algoveri_bipartite_check_safety_wit_18.
Proof. unfold algoveri_bipartite_check_safety_wit_18; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_19 : algoveri_bipartite_check_safety_wit_19.
Proof. unfold algoveri_bipartite_check_safety_wit_19; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_20 : algoveri_bipartite_check_safety_wit_20.
Proof. unfold algoveri_bipartite_check_safety_wit_20; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_21 : algoveri_bipartite_check_safety_wit_21.
Proof. unfold algoveri_bipartite_check_safety_wit_21; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_22 : algoveri_bipartite_check_safety_wit_22.
Proof. unfold algoveri_bipartite_check_safety_wit_22; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_23 : algoveri_bipartite_check_safety_wit_23.
Proof. unfold algoveri_bipartite_check_safety_wit_23; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_24 : algoveri_bipartite_check_safety_wit_24.
Proof. unfold algoveri_bipartite_check_safety_wit_24; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_25 : algoveri_bipartite_check_safety_wit_25.
Proof. unfold algoveri_bipartite_check_safety_wit_25; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_26 : algoveri_bipartite_check_safety_wit_26.
Proof. unfold algoveri_bipartite_check_safety_wit_26; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_27 : algoveri_bipartite_check_safety_wit_27.
Proof. unfold algoveri_bipartite_check_safety_wit_27; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_28 : algoveri_bipartite_check_safety_wit_28.
Proof. unfold algoveri_bipartite_check_safety_wit_28; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_29 : algoveri_bipartite_check_safety_wit_29.
Proof. unfold algoveri_bipartite_check_safety_wit_29; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_30 : algoveri_bipartite_check_safety_wit_30.
Proof. unfold algoveri_bipartite_check_safety_wit_30; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_31 : algoveri_bipartite_check_safety_wit_31.
Proof. unfold algoveri_bipartite_check_safety_wit_31; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_32 : algoveri_bipartite_check_safety_wit_32.
Proof. unfold algoveri_bipartite_check_safety_wit_32; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_33 : algoveri_bipartite_check_safety_wit_33.
Proof. unfold algoveri_bipartite_check_safety_wit_33; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_34 : algoveri_bipartite_check_safety_wit_34.
Proof. unfold algoveri_bipartite_check_safety_wit_34; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_35 : algoveri_bipartite_check_safety_wit_35.
Proof. unfold algoveri_bipartite_check_safety_wit_35; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_36 : algoveri_bipartite_check_safety_wit_36.
Proof. unfold algoveri_bipartite_check_safety_wit_36; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. assert(Hx:0<=x*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_37 : algoveri_bipartite_check_safety_wit_37.
Proof. unfold algoveri_bipartite_check_safety_wit_37; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_safety_wit_38 : algoveri_bipartite_check_safety_wit_38.
Proof. unfold algoveri_bipartite_check_safety_wit_38; intros.
assert(Hnn:0<=n_pre*n_pre<=2147483647)by nia. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_1 : algoveri_bipartite_check_partial_solve_wit_1.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_1;intros.
rewrite(IntArray.undef_seg_unfold adj_pre i (n_pre * n_pre ))by lia. subst;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_2 : algoveri_bipartite_check_partial_solve_wit_2.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_2;intros.
rewrite(IntArray.undef_seg_unfold color_pre i n_pre)by lia. subst;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_3 : algoveri_bipartite_check_partial_solve_wit_3.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_3;intros.
sep_apply(IntArray.full_split_to_missing_i u_pre i m_pre us 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_4 : algoveri_bipartite_check_partial_solve_wit_4.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_4;intros.
sep_apply(IntArray.full_split_to_missing_i v_pre i m_pre vs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_5 : algoveri_bipartite_check_partial_solve_wit_5.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_5;intros.
sep_apply(IntArray.full_split_to_missing_i adj_pre (((Znth i us 0) * n_pre ) + (Znth i vs 0) ) (n_pre * n_pre ) matrix 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_6 : algoveri_bipartite_check_partial_solve_wit_6.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_6;intros.
sep_apply(IntArray.full_split_to_missing_i v_pre i m_pre vs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_7 : algoveri_bipartite_check_partial_solve_wit_7.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_7;intros.
sep_apply(IntArray.full_split_to_missing_i u_pre i m_pre us 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_8 : algoveri_bipartite_check_partial_solve_wit_8.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_8;intros.
sep_apply(IntArray.full_split_to_missing_i adj_pre (((Znth i vs 0) * n_pre ) + (Znth i us 0) ) (n_pre * n_pre ) (replace_Znth ((((Znth (i) (us) (0)) * n_pre ) + (Znth (i) (vs) (0)) )) (1) (matrix)) 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_9 : algoveri_bipartite_check_partial_solve_wit_9.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_9;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre s n_pre base_colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_10 : algoveri_bipartite_check_partial_solve_wit_10.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_10;intros.
rewrite(IntArray.undef_seg_unfold q_pre 0 n_pre)by lia. subst;entailer!. rewrite(IntArray.undef_missing_i_unfold q_pre 0 0 n_pre)by lia. eapply derivable1_trans;[|apply derivable1_orp_intros1]. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_11 : algoveri_bipartite_check_partial_solve_wit_11.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_11;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre s n_pre base_colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_12 : algoveri_bipartite_check_partial_solve_wit_12.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_12;intros.
sep_apply(IntArray.full_split_to_missing_i q_pre h_2 t_2 queue 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_13 : algoveri_bipartite_check_partial_solve_wit_13.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_13;intros.
sep_apply(IntArray.full_split_to_missing_i adj_pre ((x * n_pre ) + y ) (n_pre * n_pre ) matrix 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_14 : algoveri_bipartite_check_partial_solve_wit_14.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_14;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre y n_pre colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_15 : algoveri_bipartite_check_partial_solve_wit_15.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_15;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre x n_pre colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_16 : algoveri_bipartite_check_partial_solve_wit_16.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_16;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre y n_pre colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_17 : algoveri_bipartite_check_partial_solve_wit_17.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_17;intros.
rewrite(IntArray.undef_seg_unfold q_pre t n_pre)by lia. subst;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_18 : algoveri_bipartite_check_partial_solve_wit_18.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_18;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre y n_pre colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
Lemma proof_of_algoveri_bipartite_check_partial_solve_wit_19 : algoveri_bipartite_check_partial_solve_wit_19.
Proof. unfold algoveri_bipartite_check_partial_solve_wit_19;intros.
sep_apply(IntArray.full_split_to_missing_i color_pre x n_pre colors 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int. Qed.
