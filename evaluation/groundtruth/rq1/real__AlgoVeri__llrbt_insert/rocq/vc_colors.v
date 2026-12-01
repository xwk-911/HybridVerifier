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

Lemma proof_of_flip_colors_rb_entail_wit_1:flip_colors_rb_entail_wit_1.
Proof. unfold flip_colors_rb_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_flip_colors_rb_entail_wit_2:flip_colors_rb_entail_wit_2.
Proof. unfold flip_colors_rb_entail_wit_2;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try lia.
 destruct l as[|j v lc a b];cbn[Root Key Color Left Right]in *;try lia.
 destruct r as[|q w rc d e];cbn[Root Key Color Left Right HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_flip_colors_rb_return_wit_4:flip_colors_rb_return_wit_4.
Proof. unfold flip_colors_rb_return_wit_4;right;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right]in *;try lia.
 destruct l as[|j v lc a b];cbn[Root Key Color Left Right]in *;try lia.
 destruct r as[|q w rc d e];cbn[Root Key Color Left Right]in *;try lia.
 cbn[FlipColors HeapTree Root];unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_flip_colors_rb_return_wit_1:flip_colors_rb_return_wit_1.
Proof. unfold flip_colors_rb_return_wit_1;right;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try contradiction.
 destruct l;destruct r;cbn[Root Key Color Left Right FlipColors HeapTree]in *;unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_flip_colors_rb_return_wit_2:flip_colors_rb_return_wit_2.
Proof. unfold flip_colors_rb_return_wit_2;right;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present]in *;try contradiction.
 destruct l;cbn[Root Key Color Left Right FlipColors HeapTree]in *;unfold NodeFields;Intros;entailer!;try lia.
Qed.

Lemma proof_of_flip_colors_rb_return_wit_3:flip_colors_rb_return_wit_3.
Proof. unfold flip_colors_rb_return_wit_3;left;intros;subst h_pre;destruct tree as[|i k c l r].
 - cbn[FlipColors Root HeapTree];entailer!.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Print Assumptions proof_of_flip_colors_rb_entail_wit_1.
Print Assumptions proof_of_flip_colors_rb_entail_wit_2.
Print Assumptions proof_of_flip_colors_rb_return_wit_4.
Print Assumptions proof_of_flip_colors_rb_return_wit_1.
Print Assumptions proof_of_flip_colors_rb_return_wit_2.
Print Assumptions proof_of_flip_colors_rb_return_wit_3.
