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
From PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.helper_lib.

Local Opaque HeapTree.
Lemma proof_of_algoveri_bst_zigzag_partial_solve_wit_1 : algoveri_bst_zigzag_partial_solve_wit_1.
Proof. unfold algoveri_bst_zigzag_partial_solve_wit_1; intros; entailer!. Qed.

Lemma proof_of_algoveri_bst_zigzag_partial_solve_wit_2 : algoveri_bst_zigzag_partial_solve_wit_2.
Proof. unfold algoveri_bst_zigzag_partial_solve_wit_2; intros; entailer!. Qed.

