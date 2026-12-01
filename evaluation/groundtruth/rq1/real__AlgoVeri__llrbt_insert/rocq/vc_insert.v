Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import vc_support vc_rotations.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.


Lemma proof_of_llrbt_insert_node_entail_wit_1:llrbt_insert_node_entail_wit_1.
Proof. unfold llrbt_insert_node_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root Key Color Left Right HeapTree Present]in *;try lia.
 unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_llrbt_insert_node_entail_wit_2_1:llrbt_insert_node_entail_wit_2_1.
Proof. unfold llrbt_insert_node_entail_wit_2_1;right;intros.
 rewrite(advance_left tree val_pre fresh ltac:(assumption)ltac:(assumption)),(prepared_left tree val_pre fresh ltac:(assumption)ltac:(assumption)).
 subst h_pre;subst retval;destruct tree as[|i k c l r];[contradiction|].
 cbn[SetLeft Root Left Right Key Color HeapTree]in *;unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_entail_wit_2_2:llrbt_insert_node_entail_wit_2_2.
Proof. unfold llrbt_insert_node_entail_wit_2_2;right;intros.
 rewrite(advance_right tree val_pre fresh ltac:(assumption)ltac:(lia)),(prepared_right tree val_pre fresh ltac:(assumption)ltac:(lia)).
 subst h_pre;subst retval;destruct tree as[|i k c l r];[contradiction|].
 cbn[SetRight Root Left Right Key Color HeapTree]in *;unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_entail_wit_2_3:llrbt_insert_node_entail_wit_2_3.
Proof. unfold llrbt_insert_node_entail_wit_2_3;right;intros.
 rewrite(advance_equal tree val_pre fresh ltac:(assumption)ltac:(lia)),(prepared_equal tree val_pre fresh ltac:(assumption)ltac:(lia)).
 subst h_pre;rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_return_wit_1:llrbt_insert_node_return_wit_1.
Proof. unfold llrbt_insert_node_return_wit_1;left;intros;rewrite insert_prepared;entailer!.
Qed.

Lemma proof_of_llrbt_insert_node_return_wit_2:llrbt_insert_node_return_wit_2.
Proof. unfold llrbt_insert_node_return_wit_2;left;intros;destruct tree as[|i k c l r].
 - rewrite advance_empty;cbn[Insert Root HeapTree];entailer!;lia.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_1_pure:llrbt_insert_node_partial_solve_wit_1_pure.
Proof. unfold llrbt_insert_node_partial_solve_wit_1_pure;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_1:llrbt_insert_node_partial_solve_wit_1.
Proof. unfold llrbt_insert_node_partial_solve_wit_1,llrbt_insert_node_partial_solve_wit_1_aux;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_2_pure:llrbt_insert_node_partial_solve_wit_2_pure.
Proof. unfold llrbt_insert_node_partial_solve_wit_2_pure;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_2:llrbt_insert_node_partial_solve_wit_2.
Proof. unfold llrbt_insert_node_partial_solve_wit_2,llrbt_insert_node_partial_solve_wit_2_aux;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_3_pure:llrbt_insert_node_partial_solve_wit_3_pure.
Proof. unfold llrbt_insert_node_partial_solve_wit_3_pure;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_3:llrbt_insert_node_partial_solve_wit_3.
Proof. unfold llrbt_insert_node_partial_solve_wit_3,llrbt_insert_node_partial_solve_wit_3_aux;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_4_pure:llrbt_insert_node_partial_solve_wit_4_pure.
Proof. unfold llrbt_insert_node_partial_solve_wit_4_pure;intros;entailer!;lia.
Qed.

Lemma proof_of_llrbt_insert_node_partial_solve_wit_4:llrbt_insert_node_partial_solve_wit_4.
Proof. unfold llrbt_insert_node_partial_solve_wit_4,llrbt_insert_node_partial_solve_wit_4_aux;intros;entailer!;lia.
Qed.

Print Assumptions proof_of_llrbt_insert_node_entail_wit_1.
Print Assumptions proof_of_llrbt_insert_node_entail_wit_2_1.
Print Assumptions proof_of_llrbt_insert_node_entail_wit_2_2.
Print Assumptions proof_of_llrbt_insert_node_entail_wit_2_3.
Print Assumptions proof_of_llrbt_insert_node_return_wit_1.
Print Assumptions proof_of_llrbt_insert_node_return_wit_2.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_1_pure.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_1.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_2_pure.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_2.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_3_pure.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_3.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_4_pure.
Print Assumptions proof_of_llrbt_insert_node_partial_solve_wit_4.
