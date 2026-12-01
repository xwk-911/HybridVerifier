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
From PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.helper_lib.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_1 : algoveri_llrbt_flipcolor_safety_wit_1.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_1; intros; entailer!. Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_2 : algoveri_llrbt_flipcolor_safety_wit_2.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_2; intros; entailer!. Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_3 : algoveri_llrbt_flipcolor_safety_wit_3.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_3; intros; entailer!. Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_4 : algoveri_llrbt_flipcolor_safety_wit_4.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_4; intros; entailer!. Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_5 : algoveri_llrbt_flipcolor_safety_wit_5.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_5; intros; entailer!. Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_safety_wit_6 : algoveri_llrbt_flipcolor_safety_wit_6.
Proof. unfold algoveri_llrbt_flipcolor_safety_wit_6; intros; entailer!. Qed.

