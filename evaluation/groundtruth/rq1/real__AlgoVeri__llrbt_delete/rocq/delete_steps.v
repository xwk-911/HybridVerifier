Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export delete_vc_support.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import delete_lemmas.
Local Open Scope Z_scope.
Lemma value_key t:Value t=Key t.
Proof. destruct t;reflexivity. Qed.
Lemma shift_left_present t:Present t->Present(ShiftLeft t).
Proof. unfold ShiftLeft;destruct(andb _ _);auto using move_left_present. Qed.
Lemma count_shift_left t:Count(ShiftLeft t)=Count t.
Proof. unfold Count;rewrite shift_left_size;reflexivity. Qed.
Lemma shift_left_move t:Present(Left t)->IsRed(Left t)=false->IsRed(Left(Left t))=false->ShiftLeft t=MoveRedLeft t.
Proof. intros Hp Hl Hll;unfold ShiftLeft;rewrite(present_nonempty _ Hp),Hl,Hll;reflexivity. Qed.
Lemma shift_left_empty t:Left t=Empty->ShiftLeft t=t.
Proof. intros H;unfold ShiftLeft;rewrite H;reflexivity. Qed.
Lemma shift_left_red t:IsRed(Left t)=true->ShiftLeft t=t.
Proof. intros H;unfold ShiftLeft;rewrite H;destruct(Nonempty(Left t));reflexivity. Qed.
Lemma shift_left_redleft t:IsRed(Left(Left t))=true->ShiftLeft t=t.
Proof. intros H;unfold ShiftLeft;rewrite H;destruct(Nonempty(Left t)),(IsRed(Left t));reflexivity. Qed.
Lemma turn_right_present t:Present t->Present(TurnRight t).
Proof. unfold TurnRight;destruct(IsRed(Left t));auto using rotate_right_present. Qed.
Lemma count_turn t:Count(TurnRight t)=Count t.
Proof. unfold Count;rewrite turn_right_size;reflexivity. Qed.
Lemma turn_red t:IsRed(Left t)=true->TurnRight t=RotateRight t.
Proof. intros H;unfold TurnRight;rewrite H;reflexivity. Qed.
Lemma turn_black t:IsRed(Left t)=false->TurnRight t=t.
Proof. intros H;unfold TurnRight;rewrite H;reflexivity. Qed.
Lemma move_right_present t:Present t->Present(MoveRedRight t).
Proof. intros H;unfold MoveRedRight;destruct(andb _ _);[apply flip_present;apply rotate_right_present|];apply flip_present;exact H. Qed.
Lemma shift_right_present t:Present t->Present(ShiftRight t).
Proof. unfold ShiftRight;destruct(andb _ _);auto using move_right_present. Qed.
Lemma current_present t:Present t->Present(RightCurrent t).
Proof. unfold RightCurrent;auto using shift_right_present,turn_right_present. Qed.
Lemma count_current t:Count(RightCurrent t)=Count t.
Proof. unfold Count,RightCurrent;rewrite shift_right_size,turn_right_size;reflexivity. Qed.
Lemma current_move t:Present(Right(TurnRight t))->IsRed(Right(TurnRight t))=false->IsRed(Left(Right(TurnRight t)))=false->RightCurrent t=MoveRedRight(TurnRight t).
Proof. intros Hp Hr Hrl;unfold RightCurrent,ShiftRight;rewrite(present_nonempty _ Hp),Hr,Hrl;reflexivity. Qed.
Lemma current_red t:IsRed(Right(TurnRight t))=true->RightCurrent t=TurnRight t.
Proof. intros H;unfold RightCurrent,ShiftRight;rewrite H;destruct(Nonempty(Right(TurnRight t)));reflexivity. Qed.
Lemma current_redleft t:IsRed(Left(Right(TurnRight t)))=true->RightCurrent t=TurnRight t.
Proof. intros H;unfold RightCurrent,ShiftRight;rewrite H;destruct(Nonempty(Right(TurnRight t))),(IsRed(Right(TurnRight t)));reflexivity. Qed.
Lemma current_empty_right t:Right(TurnRight t)=Empty->RightCurrent t=TurnRight t.
Proof. intros H;unfold RightCurrent,ShiftRight;rewrite H;reflexivity. Qed.
Lemma right_budget t fuel:Present t->Count t<fuel->Count(Right t)<fuel-1.
Proof. destruct t;[contradiction|];unfold Count;cbn[Size Right];rewrite Nat2Z.inj_succ,Nat2Z.inj_add;intros;lia. Qed.
Lemma count_with_right t r:Present t->Count(WithRight t r)=Count t-Count(Right t)+Count r.
Proof. destruct t;[contradiction|];unfold Count;cbn[WithRight Right Size];rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add;intros;lia. Qed.
Lemma count_with_value t k:Count(WithValue t k)=Count t.
Proof. destruct t;reflexivity. Qed.
Lemma continues_left t x:x<Key t->DeleteContinues t x.
Proof. unfold DeleteContinues;auto. Qed.
Lemma continues_unequal t x:Key t<=x->x<>Key(TurnRight t)->DeleteContinues t x.
Proof. unfold DeleteContinues;auto. Qed.
Lemma continues_right t x:Key t<=x->Present(Right(TurnRight t))->DeleteContinues t x.
Proof. intros Hle Hp;unfold DeleteContinues;right;split;[exact Hle|right;apply present_nonempty;exact Hp]. Qed.
Lemma continues_no_early t x:DeleteContinues t x->Key t<=x->
 andb(Z.eqb x(Key(TurnRight t)))(negb(Nonempty(Right(TurnRight t))))=false.
Proof.
 unfold DeleteContinues;intros Hcont Hge;destruct Hcont as[Hlt|[Hle Hstate]];[lia|];destruct Hstate as[Hneq|Hright].
 - assert(Heq:Z.eqb x(Key(TurnRight t))=false)by(apply Z.eqb_neq;exact Hneq);rewrite Heq;reflexivity.
 - rewrite Hright;destruct(Z.eqb x(Key(TurnRight t)));reflexivity.
Qed.
Lemma current_equal_has_right t x:Key t<=x->DeleteContinues t x->x=Key(RightCurrent t)->Present(Right(RightCurrent t)).
Proof.
 intros Hge Hcont Hx;unfold RightCurrent in Hx|-*.
 destruct(Nonempty(Right(ShiftRight(TurnRight t))))eqn:Hnon.
 - destruct(Right(ShiftRight(TurnRight t)));[discriminate|discriminate].
 - destruct(shift_right_empty_right _ Hnon)as[Hempty Hid].
   rewrite Hid in Hx;pose proof(continues_no_early t x Hcont Hge)as Hno.
   change(x=Key(TurnRight t))in Hx;rewrite<-Hx,Z.eqb_refl,Hempty in Hno;discriminate.
Qed.
Lemma prepared_left t x fuel:x<Key t->DeletePrepared t x fuel=WithLeft(ShiftLeft t)(DeleteAt(Left(ShiftLeft t))x(fuel-1)).
Proof. intros H;unfold DeletePrepared;assert(Hlt:Z.ltb x(Key t)=true)by(apply Z.ltb_lt;exact H);rewrite Hlt;reflexivity. Qed.
Lemma prepared_right t x fuel:Key t<=x->x<>Key(RightCurrent t)->
 DeletePrepared t x fuel=WithRight(RightCurrent t)(DeleteAt(Right(RightCurrent t))x(fuel-1)).
Proof.
 intros Hge Hneq;unfold DeletePrepared.
 assert(Hlt:Z.ltb x(Key t)=false)by(apply Z.ltb_ge;lia).
 assert(Heq:Z.eqb x(Key(RightCurrent t))=false)by(apply Z.eqb_neq;exact Hneq);rewrite Hlt,Heq;reflexivity.
Qed.
Lemma prepared_min t x fuel:Key t<=x->x=Key(RightCurrent t)->Present(Right(RightCurrent t))->
 DeletePrepared t x fuel=WithValue(WithRight(RightCurrent t)(DeleteMinAt(Right(RightCurrent t))(fuel-1)))(Key(MinNode(Right(RightCurrent t)))).
Proof.
 intros Hge Hx Hp;unfold DeletePrepared.
 assert(Hlt:Z.ltb x(Key t)=false)by(apply Z.ltb_ge;lia).
 rewrite Hlt,Hx,Z.eqb_refl.
 assert(Hn:Nonempty(MinNode(Right(RightCurrent t)))=true)by(rewrite min_node_nonempty;apply present_nonempty;exact Hp).
 rewrite Hn;reflexivity.
Qed.
Lemma delete_at_empty x fuel:DeleteAt Empty x fuel=Empty.
Proof. unfold DeleteAt;destruct(Z.to_nat fuel);reflexivity. Qed.
Lemma delete_step t x fuel:Count t<fuel->DeleteContinues t x->DeleteAt t x fuel=Fixup(DeletePrepared t x fuel).
Proof.
 intros Hfuel Hcont;assert(Hpositive:0<fuel)by(pose proof(count_nonnegative t);lia).
 unfold DeleteAt;rewrite(zfuel_step fuel Hpositive).
 destruct t as[|i k c l r].
 - change(Empty=Fixup(if Z.ltb x 0 then Empty else if Z.eqb x 0 then Empty else Empty));destruct(Z.ltb x 0);[reflexivity|destruct(Z.eqb x 0);reflexivity].
 - cbn[DeleteFuel];unfold DeletePrepared;rewrite !value_key.
   destruct(Z.ltb x(Key(Node i k c l r)))eqn:Hlt.
   + reflexivity.
   + apply Z.ltb_ge in Hlt.
     pose proof(continues_no_early _ _ Hcont Hlt)as Hno.
     repeat rewrite value_key;rewrite Hno;repeat rewrite value_key;fold(RightCurrent(Node i k c l r)).
     destruct(Z.eqb x(Key(RightCurrent(Node i k c l r))));[destruct(Nonempty(MinNode(Right(RightCurrent(Node i k c l r)))))|];repeat rewrite value_key;reflexivity.
Qed.
Lemma delete_at_leaf t x fuel:Count t<fuel->Key t<=x->x=Key(TurnRight t)->Right(TurnRight t)=Empty->DeleteAt t x fuel=Empty.
Proof.
 intros Hfuel Hge Hx Hr;assert(Hpositive:0<fuel)by(pose proof(count_nonnegative t);lia).
 unfold DeleteAt;rewrite(zfuel_step fuel Hpositive);destruct t as[|i k c l r];[reflexivity|].
 cbn[DeleteFuel];rewrite !value_key;assert(Hlt:Z.ltb x(Key(Node i k c l r))=false)by(apply Z.ltb_ge;exact Hge).
 rewrite Hlt;repeat rewrite value_key;rewrite<-Hx,Z.eqb_refl,Hr;reflexivity.
Qed.
