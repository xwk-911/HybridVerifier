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
From PVbenchAlgoVeri.AlgoVeri.bst_zigzig.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzig.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzig.rocq.helper_lib.


Lemma proof_of_rotate_right_entail_wit_1 : rotate_right_entail_wit_1.
Proof. unfold rotate_right_entail_wit_1; left; intros.
 cbn [HeapTree Root]. unfold NodeFields. Intros. entailer!.
Qed.

Lemma proof_of_rotate_right_return_wit_1 : rotate_right_return_wit_1.
Proof. unfold rotate_right_return_wit_1; left; intros.
 pose proof (zig_elements root_pre child_index root_value child_value a b c).
 cbn [HeapTree Root]. unfold NodeFields. entailer!.
Qed.

Local Opaque HeapTree.
Lemma proof_of_algoveri_bst_zigzig_return_wit_1 : algoveri_bst_zigzig_return_wit_1.
Proof. unfold algoveri_bst_zigzig_return_wit_1; left; intros.
 subst retval_2.
 assert (Hbst : BST (Node grand_index gv a (Node parent_index pv b (Node root_pre rv c d)))).
 { unfold BST in *. rewrite PreH2, PreH4. assumption. }
 entailer!; etransitivity; eassumption.
Qed.
