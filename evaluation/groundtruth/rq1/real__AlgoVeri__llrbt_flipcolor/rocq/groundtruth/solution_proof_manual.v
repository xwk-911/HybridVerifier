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

Lemma proof_of_algoveri_llrbt_flipcolor_entail_wit_1 : algoveri_llrbt_flipcolor_entail_wit_1.
Proof. unfold algoveri_llrbt_flipcolor_entail_wit_1; left; intros.
 cbn [HeapTree Root]. unfold NodeFields. Intros. entailer!.
Qed.

Lemma proof_of_algoveri_llrbt_flipcolor_return_wit_1 : algoveri_llrbt_flipcolor_return_wit_1.
Proof. unfold algoveri_llrbt_flipcolor_return_wit_1; left; intros.
 pose proof (flip_result root_pre left_index right_index rv lv uv col a b c d ltac:(lia)) as Hresult.
 replace (1-(1-col)) with col by lia.
 cbn [HeapTree Root]. unfold NodeFields. entailer!.
Qed.
