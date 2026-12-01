Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import helper_lib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma proof_of_rotate_left_rb_entail_wit_1:rotate_left_rb_entail_wit_1.
Proof. unfold rotate_left_rb_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_rotate_left_rb_entail_wit_2:rotate_left_rb_entail_wit_2.
Proof. unfold rotate_left_rb_entail_wit_2;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try lia.
 destruct r as[|j v d a b];cbn[Root Key Color Left Right HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_rotate_left_rb_return_wit_1:rotate_left_rb_return_wit_1.
Proof. unfold rotate_left_rb_return_wit_1;right;intros;subst h_pre;subst x;destruct tree as[|i k c l r];cbn[Root Key Color Left Right]in *;try lia.
 destruct r as[|j v d a b];cbn[Root Key Color Left Right]in *;try lia.
 cbn[RotateLeft HeapTree Root];unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_rotate_left_rb_return_wit_2:rotate_left_rb_return_wit_2.
Proof. unfold rotate_left_rb_return_wit_2;right;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try contradiction.
 destruct r as[|j v d a b];cbn[RotateLeft Root HeapTree Key Color Left Right]in *;unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_rotate_left_rb_return_wit_3:rotate_left_rb_return_wit_3.
Proof. unfold rotate_left_rb_return_wit_3;left;intros;subst h_pre;destruct tree as[|i k c l r].
 - cbn[RotateLeft Root HeapTree];entailer!.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Lemma proof_of_rotate_right_rb_entail_wit_1:rotate_right_rb_entail_wit_1.
Proof. unfold rotate_right_rb_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_rotate_right_rb_entail_wit_2:rotate_right_rb_entail_wit_2.
Proof. unfold rotate_right_rb_entail_wit_2;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try lia.
 destruct l as[|j v d a b];cbn[Root Key Color Left Right HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_rotate_right_rb_return_wit_1:rotate_right_rb_return_wit_1.
Proof. unfold rotate_right_rb_return_wit_1;right;intros;subst h_pre;subst x;destruct tree as[|i k c l r];cbn[Root Key Color Left Right]in *;try lia.
 destruct l as[|j v d a b];cbn[Root Key Color Left Right]in *;try lia.
 cbn[RotateRight HeapTree Root];unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_rotate_right_rb_return_wit_2:rotate_right_rb_return_wit_2.
Proof. unfold rotate_right_rb_return_wit_2;right;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try contradiction.
 destruct l as[|j v d a b];cbn[RotateRight Root HeapTree Key Color Left Right]in *;unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_rotate_right_rb_return_wit_3:rotate_right_rb_return_wit_3.
Proof. unfold rotate_right_rb_return_wit_3;left;intros;subst h_pre;destruct tree as[|i k c l r].
 - cbn[RotateRight Root HeapTree];entailer!.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Print Assumptions proof_of_rotate_left_rb_entail_wit_1.
Print Assumptions proof_of_rotate_left_rb_entail_wit_2.
Print Assumptions proof_of_rotate_left_rb_return_wit_1.
Print Assumptions proof_of_rotate_left_rb_return_wit_2.
Print Assumptions proof_of_rotate_left_rb_return_wit_3.
Print Assumptions proof_of_rotate_right_rb_entail_wit_1.
Print Assumptions proof_of_rotate_right_rb_entail_wit_2.
Print Assumptions proof_of_rotate_right_rb_return_wit_1.
Print Assumptions proof_of_rotate_right_rb_return_wit_2.
Print Assumptions proof_of_rotate_right_rb_return_wit_3.
