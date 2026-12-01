Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.helper_lib.
Local Opaque IntArray.full IntArray.missing_i.
Local Opaque Int64Array.full Int64Array.missing_i Int64Array.undef_full Int64Array.undef_seg.
From PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq Require Import helper_lib.

Lemma proof_of_algoveri_linearsys_gf2_safety_wit_1 : algoveri_linearsys_gf2_safety_wit_1.
Proof. unfold algoveri_linearsys_gf2_safety_wit_1; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_2 : algoveri_linearsys_gf2_safety_wit_2.
Proof. unfold algoveri_linearsys_gf2_safety_wit_2; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_3 : algoveri_linearsys_gf2_safety_wit_3.
Proof. unfold algoveri_linearsys_gf2_safety_wit_3; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_4 : algoveri_linearsys_gf2_safety_wit_4.
Proof. unfold algoveri_linearsys_gf2_safety_wit_4; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_5 : algoveri_linearsys_gf2_safety_wit_5.
Proof. unfold algoveri_linearsys_gf2_safety_wit_5; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_6 : algoveri_linearsys_gf2_safety_wit_6.
Proof. unfold algoveri_linearsys_gf2_safety_wit_6; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_7 : algoveri_linearsys_gf2_safety_wit_7.
Proof. unfold algoveri_linearsys_gf2_safety_wit_7; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_8 : algoveri_linearsys_gf2_safety_wit_8.
Proof. unfold algoveri_linearsys_gf2_safety_wit_8; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_9 : algoveri_linearsys_gf2_safety_wit_9.
Proof. unfold algoveri_linearsys_gf2_safety_wit_9; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_10 : algoveri_linearsys_gf2_safety_wit_10.
Proof. unfold algoveri_linearsys_gf2_safety_wit_10; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_11 : algoveri_linearsys_gf2_safety_wit_11.
Proof. unfold algoveri_linearsys_gf2_safety_wit_11; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_12 : algoveri_linearsys_gf2_safety_wit_12.
Proof. unfold algoveri_linearsys_gf2_safety_wit_12; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_13 : algoveri_linearsys_gf2_safety_wit_13.
Proof. unfold algoveri_linearsys_gf2_safety_wit_13; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_14 : algoveri_linearsys_gf2_safety_wit_14.
Proof. unfold algoveri_linearsys_gf2_safety_wit_14; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_15 : algoveri_linearsys_gf2_safety_wit_15.
Proof. unfold algoveri_linearsys_gf2_safety_wit_15; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_16 : algoveri_linearsys_gf2_safety_wit_16.
Proof. unfold algoveri_linearsys_gf2_safety_wit_16; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_17 : algoveri_linearsys_gf2_safety_wit_17.
Proof. unfold algoveri_linearsys_gf2_safety_wit_17; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_18 : algoveri_linearsys_gf2_safety_wit_18.
Proof. unfold algoveri_linearsys_gf2_safety_wit_18; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_19 : algoveri_linearsys_gf2_safety_wit_19.
Proof. unfold algoveri_linearsys_gf2_safety_wit_19; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_20 : algoveri_linearsys_gf2_safety_wit_20.
Proof. unfold algoveri_linearsys_gf2_safety_wit_20; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_21 : algoveri_linearsys_gf2_safety_wit_21.
Proof. unfold algoveri_linearsys_gf2_safety_wit_21; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_22 : algoveri_linearsys_gf2_safety_wit_22.
Proof. unfold algoveri_linearsys_gf2_safety_wit_22; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_23 : algoveri_linearsys_gf2_safety_wit_23.
Proof. unfold algoveri_linearsys_gf2_safety_wit_23; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_24 : algoveri_linearsys_gf2_safety_wit_24.
Proof. unfold algoveri_linearsys_gf2_safety_wit_24; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_25 : algoveri_linearsys_gf2_safety_wit_25.
Proof. unfold algoveri_linearsys_gf2_safety_wit_25; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_26 : algoveri_linearsys_gf2_safety_wit_26.
Proof. unfold algoveri_linearsys_gf2_safety_wit_26; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_27 : algoveri_linearsys_gf2_safety_wit_27.
Proof. unfold algoveri_linearsys_gf2_safety_wit_27; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_28 : algoveri_linearsys_gf2_safety_wit_28.
Proof. unfold algoveri_linearsys_gf2_safety_wit_28; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_29 : algoveri_linearsys_gf2_safety_wit_29.
Proof. unfold algoveri_linearsys_gf2_safety_wit_29; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_30 : algoveri_linearsys_gf2_safety_wit_30.
Proof. unfold algoveri_linearsys_gf2_safety_wit_30; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_31 : algoveri_linearsys_gf2_safety_wit_31.
Proof. unfold algoveri_linearsys_gf2_safety_wit_31; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_32 : algoveri_linearsys_gf2_safety_wit_32.
Proof. unfold algoveri_linearsys_gf2_safety_wit_32; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_33 : algoveri_linearsys_gf2_safety_wit_33.
Proof. unfold algoveri_linearsys_gf2_safety_wit_33; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_34 : algoveri_linearsys_gf2_safety_wit_34.
Proof. unfold algoveri_linearsys_gf2_safety_wit_34; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_35 : algoveri_linearsys_gf2_safety_wit_35.
Proof. unfold algoveri_linearsys_gf2_safety_wit_35; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_36 : algoveri_linearsys_gf2_safety_wit_36.
Proof. unfold algoveri_linearsys_gf2_safety_wit_36; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_37 : algoveri_linearsys_gf2_safety_wit_37.
Proof. unfold algoveri_linearsys_gf2_safety_wit_37; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_38 : algoveri_linearsys_gf2_safety_wit_38.
Proof. unfold algoveri_linearsys_gf2_safety_wit_38; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_39 : algoveri_linearsys_gf2_safety_wit_39.
Proof. unfold algoveri_linearsys_gf2_safety_wit_39; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_40 : algoveri_linearsys_gf2_safety_wit_40.
Proof. unfold algoveri_linearsys_gf2_safety_wit_40; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_41 : algoveri_linearsys_gf2_safety_wit_41.
Proof. unfold algoveri_linearsys_gf2_safety_wit_41; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_42 : algoveri_linearsys_gf2_safety_wit_42.
Proof. unfold algoveri_linearsys_gf2_safety_wit_42; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_43 : algoveri_linearsys_gf2_safety_wit_43.
Proof. unfold algoveri_linearsys_gf2_safety_wit_43; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_44 : algoveri_linearsys_gf2_safety_wit_44.
Proof. unfold algoveri_linearsys_gf2_safety_wit_44; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_45 : algoveri_linearsys_gf2_safety_wit_45.
Proof. unfold algoveri_linearsys_gf2_safety_wit_45; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_46 : algoveri_linearsys_gf2_safety_wit_46.
Proof. unfold algoveri_linearsys_gf2_safety_wit_46; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_47 : algoveri_linearsys_gf2_safety_wit_47.
Proof. unfold algoveri_linearsys_gf2_safety_wit_47; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_48 : algoveri_linearsys_gf2_safety_wit_48.
Proof. unfold algoveri_linearsys_gf2_safety_wit_48; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_49 : algoveri_linearsys_gf2_safety_wit_49.
Proof. unfold algoveri_linearsys_gf2_safety_wit_49; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_50 : algoveri_linearsys_gf2_safety_wit_50.
Proof. unfold algoveri_linearsys_gf2_safety_wit_50; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_51 : algoveri_linearsys_gf2_safety_wit_51.
Proof. unfold algoveri_linearsys_gf2_safety_wit_51; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_52 : algoveri_linearsys_gf2_safety_wit_52.
Proof. unfold algoveri_linearsys_gf2_safety_wit_52; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_53 : algoveri_linearsys_gf2_safety_wit_53.
Proof. unfold algoveri_linearsys_gf2_safety_wit_53; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_54 : algoveri_linearsys_gf2_safety_wit_54.
Proof. unfold algoveri_linearsys_gf2_safety_wit_54; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_55 : algoveri_linearsys_gf2_safety_wit_55.
Proof. unfold algoveri_linearsys_gf2_safety_wit_55; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_56 : algoveri_linearsys_gf2_safety_wit_56.
Proof. unfold algoveri_linearsys_gf2_safety_wit_56; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_57 : algoveri_linearsys_gf2_safety_wit_57.
Proof. unfold algoveri_linearsys_gf2_safety_wit_57; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_58 : algoveri_linearsys_gf2_safety_wit_58.
Proof. unfold algoveri_linearsys_gf2_safety_wit_58; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_59 : algoveri_linearsys_gf2_safety_wit_59.
Proof. unfold algoveri_linearsys_gf2_safety_wit_59; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_60 : algoveri_linearsys_gf2_safety_wit_60.
Proof. unfold algoveri_linearsys_gf2_safety_wit_60; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_61 : algoveri_linearsys_gf2_safety_wit_61.
Proof. unfold algoveri_linearsys_gf2_safety_wit_61; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_safety_wit_62 : algoveri_linearsys_gf2_safety_wit_62.
Proof. unfold algoveri_linearsys_gf2_safety_wit_62; intros;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_1 : algoveri_linearsys_gf2_partial_solve_wit_1.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_1; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((r * cols_pre ) + col ) (rows_pre * cols_pre ) mat 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_2 : algoveri_linearsys_gf2_partial_solve_wit_2.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_2; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((rank * cols_pre ) + c ) (rows_pre * cols_pre ) swapped 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_3 : algoveri_linearsys_gf2_partial_solve_wit_3.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_3; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((pivot * cols_pre ) + c ) (rows_pre * cols_pre ) swapped 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_4 : algoveri_linearsys_gf2_partial_solve_wit_4.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_4; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((rank * cols_pre ) + c ) (rows_pre * cols_pre ) swapped 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_5 : algoveri_linearsys_gf2_partial_solve_wit_5.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_5; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((pivot * cols_pre ) + c ) (rows_pre * cols_pre ) (replace_Znth (((rank * cols_pre ) + c )) ((Znth ((pivot * cols_pre ) + c ) swapped 0)) (swapped)) 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_6 : algoveri_linearsys_gf2_partial_solve_wit_6.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_6; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre rank rows_pre rr 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_7 : algoveri_linearsys_gf2_partial_solve_wit_7.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_7; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre pivot rows_pre rr 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_8 : algoveri_linearsys_gf2_partial_solve_wit_8.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_8; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre rank rows_pre rr 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_9 : algoveri_linearsys_gf2_partial_solve_wit_9.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_9; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre pivot rows_pre (replace_Znth (rank) ((Znth pivot rr 0)) (rr)) 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_10 : algoveri_linearsys_gf2_partial_solve_wit_10.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_10; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((r * cols_pre ) + col ) (rows_pre * cols_pre ) elmat 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_11 : algoveri_linearsys_gf2_partial_solve_wit_11.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_11; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((r * cols_pre ) + c ) (rows_pre * cols_pre ) added 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_12 : algoveri_linearsys_gf2_partial_solve_wit_12.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_12; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((rank * cols_pre ) + c ) (rows_pre * cols_pre ) added 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_13 : algoveri_linearsys_gf2_partial_solve_wit_13.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_13; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((r * cols_pre ) + c ) (rows_pre * cols_pre ) added 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_14 : algoveri_linearsys_gf2_partial_solve_wit_14.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_14; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre r rows_pre elrhs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_15 : algoveri_linearsys_gf2_partial_solve_wit_15.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_15; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre rank rows_pre elrhs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_16 : algoveri_linearsys_gf2_partial_solve_wit_16.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_16; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre r rows_pre elrhs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_17 : algoveri_linearsys_gf2_partial_solve_wit_17.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_17; intros.
rewrite(IntArray.undef_seg_unfold solution_pre i cols_pre)by lia. subst;entailer!. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_18 : algoveri_linearsys_gf2_partial_solve_wit_18.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_18; intros.
sep_apply(IntArray.full_split_to_missing_i matrix_pre ((r * cols_pre ) + c ) (rows_pre * cols_pre ) finalmat 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_19 : algoveri_linearsys_gf2_partial_solve_wit_19.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_19; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre r rows_pre finalrhs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_20 : algoveri_linearsys_gf2_partial_solve_wit_20.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_20; intros.
sep_apply(IntArray.full_split_to_missing_i rhs_pre r rows_pre finalrhs 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
Lemma proof_of_algoveri_linearsys_gf2_partial_solve_wit_21 : algoveri_linearsys_gf2_partial_solve_wit_21.
Proof. unfold algoveri_linearsys_gf2_partial_solve_wit_21; intros.
sep_apply(IntArray.full_split_to_missing_i solution_pre pivot_col cols_pre ss 0 ltac:(lia)). subst;entailer!;try apply store_int_undef_store_int;try apply store_int64_undef_store_int64. Qed.
