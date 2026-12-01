Require Import Coq.ZArith.ZArith Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export vc_support heap_lemmas.
Lemma present_nonempty t:Present t->Nonempty t=true.
Proof. destruct t;[intros H;contradiction|reflexivity]. Qed.
Lemma move_right_rotate t:Present(FlipColors t)->IsRed(Left(Left(FlipColors t)))=true->
 MoveRedRight t=FlipColors(RotateRight(FlipColors t)).
Proof. intros Hp Hr;unfold MoveRedRight;rewrite(present_nonempty _ Hp),Hr;reflexivity. Qed.
Lemma move_right_no_red t:IsRed(Left(Left(FlipColors t)))=false->MoveRedRight t=FlipColors t.
Proof. intros Hr;unfold MoveRedRight;rewrite Hr;destruct(Nonempty(FlipColors t));reflexivity. Qed.
Lemma move_right_empty t:FlipColors t=Empty->MoveRedRight t=Empty.
Proof. intros H;unfold MoveRedRight;rewrite H;reflexivity. Qed.
Print Assumptions present_nonempty.
Print Assumptions move_right_rotate.
Print Assumptions move_right_no_red.
Print Assumptions move_right_empty.
Lemma move_left_rotate t:Present(FlipColors t)->Present(Right(FlipColors t))->IsRed(Left(Right(FlipColors t)))=true->
 MoveRedLeft t=FlipColors(RotateLeft(WithRight(FlipColors t)(RotateRight(Right(FlipColors t))))).
Proof. intros Hp Hrp Hr;unfold MoveRedLeft;rewrite(present_nonempty _ Hp),(present_nonempty _ Hrp),Hr;reflexivity. Qed.
Lemma move_left_no_red t:IsRed(Left(Right(FlipColors t)))=false->MoveRedLeft t=FlipColors t.
Proof. intros Hr;unfold MoveRedLeft;rewrite Hr;destruct(Nonempty(FlipColors t)),(Nonempty(Right(FlipColors t)));reflexivity. Qed.
Lemma move_left_no_right t:Right(FlipColors t)=Empty->MoveRedLeft t=FlipColors t.
Proof. intros H;unfold MoveRedLeft;rewrite H;destruct(Nonempty(FlipColors t));reflexivity. Qed.
Lemma move_left_empty t:FlipColors t=Empty->MoveRedLeft t=Empty.
Proof. intros H;unfold MoveRedLeft;rewrite H;reflexivity. Qed.
Print Assumptions move_left_rotate.
Print Assumptions move_left_no_red.
Print Assumptions move_left_no_right.
Print Assumptions move_left_empty.
