Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import helper_lib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_new_rb_node_safety_wit_1 : new_rb_node_safety_wit_1.
Proof. unfold new_rb_node_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_new_rb_node_safety_wit_2 : new_rb_node_safety_wit_2.
Proof. unfold new_rb_node_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_new_rb_node_safety_wit_3 : new_rb_node_safety_wit_3.
Proof. unfold new_rb_node_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_new_rb_node_safety_wit_4 : new_rb_node_safety_wit_4.
Proof. unfold new_rb_node_safety_wit_4;intros;entailer!;lia. Qed.

Lemma proof_of_new_rb_node_safety_wit_5 : new_rb_node_safety_wit_5.
Proof. unfold new_rb_node_safety_wit_5;intros;entailer!;lia. Qed.

Lemma proof_of_new_rb_node_safety_wit_6 : new_rb_node_safety_wit_6.
Proof. unfold new_rb_node_safety_wit_6;intros;entailer!;lia. Qed.

Lemma proof_of_is_red_safety_wit_1 : is_red_safety_wit_1.
Proof. unfold is_red_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_is_red_safety_wit_2 : is_red_safety_wit_2.
Proof. unfold is_red_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_is_red_safety_wit_3 : is_red_safety_wit_3.
Proof. unfold is_red_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_left_of_safety_wit_1 : left_of_safety_wit_1.
Proof. unfold left_of_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_left_of_safety_wit_2 : left_of_safety_wit_2.
Proof. unfold left_of_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_left_rb_safety_wit_1 : rotate_left_rb_safety_wit_1.
Proof. unfold rotate_left_rb_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_left_rb_safety_wit_2 : rotate_left_rb_safety_wit_2.
Proof. unfold rotate_left_rb_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_left_rb_safety_wit_3 : rotate_left_rb_safety_wit_3.
Proof. unfold rotate_left_rb_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_right_rb_safety_wit_1 : rotate_right_rb_safety_wit_1.
Proof. unfold rotate_right_rb_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_right_rb_safety_wit_2 : rotate_right_rb_safety_wit_2.
Proof. unfold rotate_right_rb_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_rotate_right_rb_safety_wit_3 : rotate_right_rb_safety_wit_3.
Proof. unfold rotate_right_rb_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_1 : flip_colors_rb_safety_wit_1.
Proof. unfold flip_colors_rb_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_2 : flip_colors_rb_safety_wit_2.
Proof. unfold flip_colors_rb_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_3 : flip_colors_rb_safety_wit_3.
Proof. unfold flip_colors_rb_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_4 : flip_colors_rb_safety_wit_4.
Proof. unfold flip_colors_rb_safety_wit_4;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_5 : flip_colors_rb_safety_wit_5.
Proof. unfold flip_colors_rb_safety_wit_5;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_6 : flip_colors_rb_safety_wit_6.
Proof. unfold flip_colors_rb_safety_wit_6;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_7 : flip_colors_rb_safety_wit_7.
Proof. unfold flip_colors_rb_safety_wit_7;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_8 : flip_colors_rb_safety_wit_8.
Proof. unfold flip_colors_rb_safety_wit_8;intros;entailer!;lia. Qed.

Lemma proof_of_flip_colors_rb_safety_wit_9 : flip_colors_rb_safety_wit_9.
Proof. unfold flip_colors_rb_safety_wit_9;intros;entailer!;lia. Qed.

Lemma proof_of_fixup_rb_safety_wit_1 : fixup_rb_safety_wit_1.
Proof. unfold fixup_rb_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_llrbt_insert_node_safety_wit_1 : llrbt_insert_node_safety_wit_1.
Proof. unfold llrbt_insert_node_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_llrbt_insert_node_safety_wit_2 : llrbt_insert_node_safety_wit_2.
Proof. unfold llrbt_insert_node_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_preorder_rb_pairs_safety_wit_1 : preorder_rb_pairs_safety_wit_1.
Proof. unfold preorder_rb_pairs_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_preorder_rb_pairs_safety_wit_2 : preorder_rb_pairs_safety_wit_2.
Proof. unfold preorder_rb_pairs_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_preorder_rb_pairs_safety_wit_3 : preorder_rb_pairs_safety_wit_3.
Proof. unfold preorder_rb_pairs_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_preorder_rb_pairs_safety_wit_4 : preorder_rb_pairs_safety_wit_4.
Proof. unfold preorder_rb_pairs_safety_wit_4;intros;entailer!;lia. Qed.

Lemma proof_of_preorder_rb_pairs_safety_wit_5 : preorder_rb_pairs_safety_wit_5.
Proof. unfold preorder_rb_pairs_safety_wit_5;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_1 : algoveri_llrbt_insert_safety_wit_1.
Proof. unfold algoveri_llrbt_insert_safety_wit_1;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_2 : algoveri_llrbt_insert_safety_wit_2.
Proof. unfold algoveri_llrbt_insert_safety_wit_2;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_3 : algoveri_llrbt_insert_safety_wit_3.
Proof. unfold algoveri_llrbt_insert_safety_wit_3;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_4 : algoveri_llrbt_insert_safety_wit_4.
Proof. unfold algoveri_llrbt_insert_safety_wit_4;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_5 : algoveri_llrbt_insert_safety_wit_5.
Proof. unfold algoveri_llrbt_insert_safety_wit_5;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_6 : algoveri_llrbt_insert_safety_wit_6.
Proof. unfold algoveri_llrbt_insert_safety_wit_6;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_7 : algoveri_llrbt_insert_safety_wit_7.
Proof. unfold algoveri_llrbt_insert_safety_wit_7;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_8 : algoveri_llrbt_insert_safety_wit_8.
Proof. unfold algoveri_llrbt_insert_safety_wit_8;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_9 : algoveri_llrbt_insert_safety_wit_9.
Proof. unfold algoveri_llrbt_insert_safety_wit_9;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_10 : algoveri_llrbt_insert_safety_wit_10.
Proof. unfold algoveri_llrbt_insert_safety_wit_10;intros;entailer!;lia. Qed.

Lemma proof_of_algoveri_llrbt_insert_safety_wit_11 : algoveri_llrbt_insert_safety_wit_11.
Proof. unfold algoveri_llrbt_insert_safety_wit_11;intros;entailer!;lia. Qed.

Print Assumptions proof_of_new_rb_node_safety_wit_1.
Print Assumptions proof_of_new_rb_node_safety_wit_2.
Print Assumptions proof_of_new_rb_node_safety_wit_3.
Print Assumptions proof_of_new_rb_node_safety_wit_4.
Print Assumptions proof_of_new_rb_node_safety_wit_5.
Print Assumptions proof_of_new_rb_node_safety_wit_6.
Print Assumptions proof_of_is_red_safety_wit_1.
Print Assumptions proof_of_is_red_safety_wit_2.
Print Assumptions proof_of_is_red_safety_wit_3.
Print Assumptions proof_of_left_of_safety_wit_1.
Print Assumptions proof_of_left_of_safety_wit_2.
Print Assumptions proof_of_rotate_left_rb_safety_wit_1.
Print Assumptions proof_of_rotate_left_rb_safety_wit_2.
Print Assumptions proof_of_rotate_left_rb_safety_wit_3.
Print Assumptions proof_of_rotate_right_rb_safety_wit_1.
Print Assumptions proof_of_rotate_right_rb_safety_wit_2.
Print Assumptions proof_of_rotate_right_rb_safety_wit_3.
Print Assumptions proof_of_flip_colors_rb_safety_wit_1.
Print Assumptions proof_of_flip_colors_rb_safety_wit_2.
Print Assumptions proof_of_flip_colors_rb_safety_wit_3.
Print Assumptions proof_of_flip_colors_rb_safety_wit_4.
Print Assumptions proof_of_flip_colors_rb_safety_wit_5.
Print Assumptions proof_of_flip_colors_rb_safety_wit_6.
Print Assumptions proof_of_flip_colors_rb_safety_wit_7.
Print Assumptions proof_of_flip_colors_rb_safety_wit_8.
Print Assumptions proof_of_flip_colors_rb_safety_wit_9.
Print Assumptions proof_of_fixup_rb_safety_wit_1.
Print Assumptions proof_of_llrbt_insert_node_safety_wit_1.
Print Assumptions proof_of_llrbt_insert_node_safety_wit_2.
Print Assumptions proof_of_preorder_rb_pairs_safety_wit_1.
Print Assumptions proof_of_preorder_rb_pairs_safety_wit_2.
Print Assumptions proof_of_preorder_rb_pairs_safety_wit_3.
Print Assumptions proof_of_preorder_rb_pairs_safety_wit_4.
Print Assumptions proof_of_preorder_rb_pairs_safety_wit_5.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_1.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_2.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_3.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_4.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_5.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_6.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_7.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_8.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_9.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_10.
Print Assumptions proof_of_algoveri_llrbt_insert_safety_wit_11.
