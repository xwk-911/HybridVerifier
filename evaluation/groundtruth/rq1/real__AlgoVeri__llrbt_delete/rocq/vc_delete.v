Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import delete_steps.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma proof_of_llrbt_delete_node_entail_wit_1:llrbt_delete_node_entail_wit_1.
Proof. unfold llrbt_delete_node_entail_wit_1;left;intros;subst h_pre;destruct tree as[|i k c l r];cbn[Root]in *;try lia.
 cbn[HeapTree Key Color Left Right];unfold NodeFields;Intros;entailer!;try discriminate;lia. Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_2:llrbt_delete_node_entail_wit_2.
Proof. unfold llrbt_delete_node_entail_wit_2;right;intros;red_flags.
 assert(Hleft:Present(Left tree))by(apply root_nonnegative_present;lia).
 rewrite(shift_left_move tree Hleft ltac:(assumption)ltac:(assumption)).
 sep_apply(root_remainder_close nodes_pre(Left tree));subst h_pre.
 rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_3_1:llrbt_delete_node_entail_wit_3_1.
Proof. unfold llrbt_delete_node_entail_wit_3_1;left;intros.
 assert(Hp:Present(ShiftLeft tree))by(apply shift_left_present;assumption).
 assert(Hcount:Count(ShiftLeft tree)=Count tree)by apply count_shift_left.
 assert(Hbudget:Count(Left(ShiftLeft tree))<fuel-1)by(apply left_budget;[exact Hp|lia]).
 subst retval;match goal with H:ShiftLeft tree=MoveRedLeft tree|-_=>rewrite<-H end.
 rewrite(heap_open nodes_pre(ShiftLeft tree)Hp);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_3_3:llrbt_delete_node_entail_wit_3_3.
Proof. unfold llrbt_delete_node_entail_wit_3_3;left;intros.
 assert(Hbudget:Count(Left tree)<fuel-1)by(apply left_budget;assumption).
 sep_apply(heap_negative nodes_pre(Left tree)ltac:(assumption));Intros.
 rewrite(shift_left_empty tree H);rewrite H in *;cbn[HeapTree];entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_3_2:llrbt_delete_node_entail_wit_3_2.
Proof. unfold llrbt_delete_node_entail_wit_3_2;right;intros;red_flags.
 assert(Hbudget:Count(Left tree)<fuel-1)by(apply left_budget;assumption).
 rewrite(shift_left_red tree ltac:(assumption));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_3_4:llrbt_delete_node_entail_wit_3_4.
Proof. unfold llrbt_delete_node_entail_wit_3_4;right;intros;red_flags.
 assert(Hbudget:Count(Left tree)<fuel-1)by(apply left_budget;assumption).
 rewrite(shift_left_redleft tree ltac:(assumption));sep_apply(root_remainder_close nodes_pre(Left tree));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_4:llrbt_delete_node_entail_wit_4.
Proof. unfold llrbt_delete_node_entail_wit_4;right;intros;red_flags.
 rewrite(turn_red tree ltac:(assumption));subst h_pre.
 rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_5_1:llrbt_delete_node_entail_wit_5_1.
Proof. unfold llrbt_delete_node_entail_wit_5_1;left;intros.
 assert(Hp:Present(TurnRight tree))by(apply turn_right_present;assumption).
 assert(Hcount:Count(TurnRight tree)=Count tree)by apply count_turn.
 subst retval;match goal with H:TurnRight tree=RotateRight tree|-_=>rewrite<-H end.
 rewrite(heap_open nodes_pre(TurnRight tree)Hp);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_5_2:llrbt_delete_node_entail_wit_5_2.
Proof. unfold llrbt_delete_node_entail_wit_5_2;right;intros;red_flags;rewrite(turn_black tree ltac:(assumption));entailer!;lia. Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_6_1:llrbt_delete_node_entail_wit_6_1.
Proof. unfold llrbt_delete_node_entail_wit_6_1;right;intros;red_flags.
 assert(Hright:Present(Right(TurnRight tree)))by(apply root_nonnegative_present;lia).
 pose proof(continues_right tree val_pre ltac:(assumption)Hright)as Hcont.
 rewrite(current_move tree Hright ltac:(assumption)ltac:(assumption));subst h.
 sep_apply(root_remainder_close nodes_pre(Right(TurnRight tree))).
 rewrite(heap_open nodes_pre(TurnRight tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_6_2:llrbt_delete_node_entail_wit_6_2.
Proof. unfold llrbt_delete_node_entail_wit_6_2;right;intros;red_flags.
 assert(Hright:Present(Right(TurnRight tree)))by(apply root_nonnegative_present;lia).
 pose proof(continues_right tree val_pre ltac:(assumption)Hright)as Hcont.
 rewrite(current_move tree Hright ltac:(assumption)ltac:(assumption));subst h.
 sep_apply(root_remainder_close nodes_pre(Right(TurnRight tree))).
 rewrite(heap_open nodes_pre(TurnRight tree)ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_1:llrbt_delete_node_entail_wit_7_1.
Proof. unfold llrbt_delete_node_entail_wit_7_1;left;intros.
 assert(Hp:Present(RightCurrent tree))by(match goal with H:RightCurrent tree=MoveRedRight(TurnRight tree)|-_=>rewrite H;apply move_right_present;assumption end).
 assert(Hcount:Count(RightCurrent tree)=Count tree)by apply count_current.
 subst retval;match goal with H:RightCurrent tree=MoveRedRight(TurnRight tree)|-_=>rewrite<-H end.
 rewrite(heap_open nodes_pre(RightCurrent tree)Hp);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_2:llrbt_delete_node_entail_wit_7_2.
Proof. unfold llrbt_delete_node_entail_wit_7_2;right;intros;red_flags.
 pose proof(continues_unequal tree val_pre ltac:(assumption)ltac:(assumption))as Hcont.
 rewrite(current_red tree ltac:(assumption));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_3:llrbt_delete_node_entail_wit_7_3.
Proof. unfold llrbt_delete_node_entail_wit_7_3;right;intros;red_flags.
 assert(Hright:Present(Right(TurnRight tree)))by(apply root_nonnegative_present;lia).
 pose proof(continues_right tree val_pre ltac:(assumption)Hright)as Hcont.
 rewrite(current_red tree ltac:(assumption));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_4:llrbt_delete_node_entail_wit_7_4.
Proof. unfold llrbt_delete_node_entail_wit_7_4;right;intros.
 pose proof(continues_unequal tree val_pre ltac:(assumption)ltac:(assumption))as Hcont.
 sep_apply(heap_negative nodes_pre(Right(TurnRight tree))ltac:(assumption));Intros.
 rewrite(current_empty_right tree H),H;cbn[HeapTree];entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_5:llrbt_delete_node_entail_wit_7_5.
Proof. unfold llrbt_delete_node_entail_wit_7_5;right;intros;red_flags.
 assert(Hright:Present(Right(TurnRight tree)))by(apply root_nonnegative_present;lia).
 pose proof(continues_right tree val_pre ltac:(assumption)Hright)as Hcont.
 rewrite(current_redleft tree ltac:(assumption));sep_apply(root_remainder_close nodes_pre(Right(TurnRight tree)));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_7_6:llrbt_delete_node_entail_wit_7_6.
Proof. unfold llrbt_delete_node_entail_wit_7_6;right;intros;red_flags.
 pose proof(continues_unequal tree val_pre ltac:(assumption)ltac:(assumption))as Hcont.
 rewrite(current_redleft tree ltac:(assumption));sep_apply(root_remainder_close nodes_pre(Right(TurnRight tree)));entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_8:llrbt_delete_node_entail_wit_8.
Proof. unfold llrbt_delete_node_entail_wit_8;left;intros.
 assert(Hright:Present(Right(RightCurrent tree)))by(apply(current_equal_has_right tree val_pre);assumption).
 assert(Hbudget:Count(Right(RightCurrent tree))<fuel-1)by(apply right_budget;[assumption|lia]).
 rewrite(heap_open nodes_pre(Right(RightCurrent tree))Hright);unfold NodeFields;Intros;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_9:llrbt_delete_node_entail_wit_9.
Proof. unfold llrbt_delete_node_entail_wit_9;right;intros;subst retval.
 eapply derivable1_trans with(y:=HeapTree nodes_pre(MinNode(Right(RightCurrent tree))) **HeapContext nodes_pre path(Root(MinNode(Right(RightCurrent tree)))) **HeapTree nodes_pre(Left(RightCurrent tree))).
 - rewrite(heap_open nodes_pre(MinNode(Right(RightCurrent tree)))ltac:(assumption));unfold NodeFields;entailer!;lia.
 - sep_apply(context_fold nodes_pre path(MinNode(Right(RightCurrent tree))));rewrite PreH11;entailer!.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_10:llrbt_delete_node_entail_wit_10.
Proof. unfold llrbt_delete_node_entail_wit_10;right;intros.
 assert(Hbudget:Count(Right(RightCurrent tree))<fuel-1)by(apply right_budget;[assumption|lia]);entailer!.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_11_1:llrbt_delete_node_entail_wit_11_1.
Proof. unfold llrbt_delete_node_entail_wit_11_1;right;intros.
 pose proof(continues_left tree val_pre ltac:(assumption))as Hcont.
 rewrite(prepared_left tree val_pre fuel ltac:(assumption)).
 assert(Hdelta:Count tree-Count(WithLeft(ShiftLeft tree)(DeleteAt(Left(ShiftLeft tree))val_pre(fuel-1)))=Count(Left(ShiftLeft tree))-Count(DeleteAt(Left(ShiftLeft tree))val_pre(fuel-1)))by(rewrite count_with_left by assumption;rewrite count_shift_left;lia).
 rewrite Hdelta;subst h retval;remember(ShiftLeft tree)as current in *;destruct current as[|i k c l r];[contradiction|].
 cbn[WithLeft HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_11_2:llrbt_delete_node_entail_wit_11_2.
Proof. unfold llrbt_delete_node_entail_wit_11_2;right;intros.
 assert(Hright:Present(Right(RightCurrent tree)))by(apply(current_equal_has_right tree val_pre);assumption).
 rewrite(prepared_min tree val_pre fuel ltac:(assumption)ltac:(assumption)Hright).
 rewrite count_with_value,count_with_right by assumption;rewrite count_current.
 replace(Count tree-(Count tree-Count(Right(RightCurrent tree))+Count(DeleteMinAt(Right(RightCurrent tree))(fuel-1))))with(Count(Right(RightCurrent tree))-Count(DeleteMinAt(Right(RightCurrent tree))(fuel-1)))by lia.
 subst h retval;remember(RightCurrent tree)as current in *;destruct current as[|i k c l r];[contradiction|].
 cbn[WithValue WithRight HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_entail_wit_11_3:llrbt_delete_node_entail_wit_11_3.
Proof. unfold llrbt_delete_node_entail_wit_11_3;right;intros.
 rewrite(prepared_right tree val_pre fuel ltac:(assumption)ltac:(assumption)).
 rewrite count_with_right by assumption;rewrite count_current.
 replace(Count tree-(Count tree-Count(Right(RightCurrent tree))+Count(DeleteAt(Right(RightCurrent tree))val_pre(fuel-1))))with(Count(Right(RightCurrent tree))-Count(DeleteAt(Right(RightCurrent tree))val_pre(fuel-1)))by lia.
 subst h retval;remember(RightCurrent tree)as current in *;destruct current as[|i k c l r];[contradiction|].
 cbn[WithRight HeapTree Root Key Color Left Right]in *;unfold NodeFields;entailer!;lia.
Qed.
Lemma proof_of_llrbt_delete_node_return_wit_1:llrbt_delete_node_return_wit_1.
Proof. unfold llrbt_delete_node_return_wit_1;left;intros;rewrite(delete_step tree val_pre fuel ltac:(assumption)ltac:(assumption)),count_fixup;entailer!. Qed.
Lemma proof_of_llrbt_delete_node_return_wit_2:llrbt_delete_node_return_wit_2.
Proof. unfold llrbt_delete_node_return_wit_2;right;intros.
 sep_apply(heap_negative nodes_pre(Right(TurnRight tree))ltac:(assumption));Intros.
 rewrite(delete_at_leaf tree val_pre fuel ltac:(assumption)ltac:(assumption)ltac:(assumption)H),count_empty,Z.sub_0_r;cbn[Root HeapTree].
 eapply derivable1_trans with(y:=HeapTree nodes_pre(TurnRight tree)).
 - subst h;rewrite(heap_open nodes_pre(TurnRight tree)ltac:(assumption));rewrite H;cbn[HeapTree];unfold NodeFields;entailer!;lia.
 - sep_apply(heap_retire nodes_pre(TurnRight tree));rewrite count_turn;entailer!.
Qed.
Lemma proof_of_llrbt_delete_node_return_wit_3:llrbt_delete_node_return_wit_3.
Proof. unfold llrbt_delete_node_return_wit_3;left;intros;subst h_pre;destruct tree.
 - rewrite delete_at_empty;change(Count Empty)with 0;cbn[Root HeapTree];eapply derivable1_trans;[apply(retired_zero nodes_pre)|entailer!].
 - cbn[HeapTree Root]in *;Intros;exfalso;lia.
Qed.

Print Assumptions proof_of_llrbt_delete_node_entail_wit_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_3_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_3_3.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_3_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_3_4.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_4.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_5_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_5_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_6_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_6_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_3.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_4.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_5.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_7_6.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_8.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_9.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_10.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_11_1.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_11_2.
Print Assumptions proof_of_llrbt_delete_node_entail_wit_11_3.
Print Assumptions proof_of_llrbt_delete_node_return_wit_1.
Print Assumptions proof_of_llrbt_delete_node_return_wit_2.
Print Assumptions proof_of_llrbt_delete_node_return_wit_3.
