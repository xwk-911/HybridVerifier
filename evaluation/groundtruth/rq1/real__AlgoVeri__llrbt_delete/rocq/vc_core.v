Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import helper_lib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma proof_of_new_rb_node_entail_wit_1:new_rb_node_entail_wit_1.
Proof. unfold new_rb_node_entail_wit_1;left;intros;rewrite(pool_step nodes_pre fresh limit ltac:(lia));unfold EmptySlot;entailer!. Qed.
Lemma proof_of_new_rb_node_return_wit_1:new_rb_node_return_wit_1.
Proof. unfold new_rb_node_return_wit_1;right;intros;cbn[HeapTree Root];unfold NodeFields;entailer!. Qed.
Lemma proof_of_is_red_entail_wit_1:is_red_entail_wit_1.
Proof.
 unfold is_red_entail_wit_1;left;intros;subst idx_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present HeapTree]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.
Lemma proof_of_left_of_entail_wit_1:left_of_entail_wit_1.
Proof.
 unfold left_of_entail_wit_1;left;intros;subst idx_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right Present HeapTree]in *;try contradiction.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.
Lemma proof_of_is_red_return_wit_1:is_red_return_wit_1.
Proof.
 unfold is_red_return_wit_1;right;intros;subst idx_pre;destruct tree as[|i k c l r];[contradiction|].
 cbn[Root Key Color Left Right HeapTree]in *;unfold NodeFields,RedFlag,IsRed;cbn[Color].
 rewrite PreH9;cbn;entailer!.
Qed.
Lemma proof_of_is_red_return_wit_2:is_red_return_wit_2.
Proof.
 unfold is_red_return_wit_2;right;intros;subst idx_pre;destruct tree as[|i k c l r];[contradiction|].
 cbn[Root Key Color Left Right HeapTree]in *;unfold NodeFields,RedFlag,IsRed;cbn[Color].
 assert(Hc:Z.eqb c 0=false)by(apply Z.eqb_neq;assumption);rewrite Hc;cbn;entailer!.
Qed.
Lemma proof_of_is_red_return_wit_3:is_red_return_wit_3.
Proof.
 unfold is_red_return_wit_3;left;intros;destruct tree as[|i k c l r];
 cbn[Root HeapTree RedFlag IsRed Color]in *;Intros;entailer!;lia.
Qed.
Print Assumptions proof_of_new_rb_node_entail_wit_1.
Print Assumptions proof_of_new_rb_node_return_wit_1.
Print Assumptions proof_of_is_red_entail_wit_1.
Print Assumptions proof_of_left_of_entail_wit_1.
Print Assumptions proof_of_is_red_return_wit_1.
Print Assumptions proof_of_is_red_return_wit_2.
Print Assumptions proof_of_is_red_return_wit_3.

Lemma proof_of_left_of_return_wit_1:left_of_return_wit_1.
Proof. unfold left_of_return_wit_1;right;intros;subst idx_pre;destruct tree as[|i k c l r];[contradiction|].
 cbn[Root Key Color Left Right RootRemainder]in *;unfold NodeFields;entailer!;lia. Qed.
Lemma proof_of_left_of_return_wit_2:left_of_return_wit_2.
Proof. unfold left_of_return_wit_2;left;intros;subst idx_pre;destruct tree;cbn[Root Left RootRemainder HeapTree]in *;Intros;entailer!;lia. Qed.
Print Assumptions proof_of_left_of_return_wit_2.
Print Assumptions proof_of_left_of_return_wit_1.
