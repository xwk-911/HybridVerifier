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
From PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.helper_lib.
Local Opaque IntArray.full IntArray.missing_i.
Local Opaque IntArray.undef_full IntArray.undef_seg.
Lemma proof_of_algoveri_unionfind_find_safety_wit_1 : algoveri_unionfind_find_safety_wit_1.
Proof. unfold algoveri_unionfind_find_safety_wit_1; intros n_pre parent_pre i_pre rr pp PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_2 : algoveri_unionfind_find_safety_wit_2.
Proof. unfold algoveri_unionfind_find_safety_wit_2; intros n_pre parent_pre i_pre rr pp PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_3 : algoveri_unionfind_find_safety_wit_3.
Proof. unfold algoveri_unionfind_find_safety_wit_3; intros n_pre parent_pre i_pre rr pp PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_4 : algoveri_unionfind_find_safety_wit_4.
Proof. unfold algoveri_unionfind_find_safety_wit_4; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_5 : algoveri_unionfind_find_safety_wit_5.
Proof. unfold algoveri_unionfind_find_safety_wit_5; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_6 : algoveri_unionfind_find_safety_wit_6.
Proof. unfold algoveri_unionfind_find_safety_wit_6; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_7 : algoveri_unionfind_find_safety_wit_7.
Proof. unfold algoveri_unionfind_find_safety_wit_7; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_8 : algoveri_unionfind_find_safety_wit_8.
Proof. unfold algoveri_unionfind_find_safety_wit_8; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_safety_wit_9 : algoveri_unionfind_find_safety_wit_9.
Proof. unfold algoveri_unionfind_find_safety_wit_9; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_partial_solve_wit_1 : algoveri_unionfind_find_partial_solve_wit_1.
Proof. unfold algoveri_unionfind_find_partial_solve_wit_1; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21.
 sep_apply(IntArray.full_split_to_missing_i parent_pre root n_pre pp 0 ltac:(lia)). entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_partial_solve_wit_2 : algoveri_unionfind_find_partial_solve_wit_2.
Proof. unfold algoveri_unionfind_find_partial_solve_wit_2; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
 sep_apply(IntArray.full_split_to_missing_i parent_pre root n_pre pp 0 ltac:(lia)). entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_partial_solve_wit_3 : algoveri_unionfind_find_partial_solve_wit_3.
Proof. unfold algoveri_unionfind_find_partial_solve_wit_3; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41.
 sep_apply(IntArray.full_split_to_missing_i parent_pre i n_pre current 0 ltac:(lia)). entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_partial_solve_wit_4 : algoveri_unionfind_find_partial_solve_wit_4.
Proof. unfold algoveri_unionfind_find_partial_solve_wit_4; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42.
 sep_apply(IntArray.full_split_to_missing_i parent_pre i n_pre current 0 ltac:(lia)). entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_partial_solve_wit_5 : algoveri_unionfind_find_partial_solve_wit_5.
Proof. unfold algoveri_unionfind_find_partial_solve_wit_5; intros n_pre parent_pre i_pre rr pp root current root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42.
 sep_apply(IntArray.full_split_to_missing_i parent_pre i n_pre current 0 ltac:(lia)). sep_apply store_int_undef_store_int. entailer!. Qed.

