Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export helper_lib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import math_audit.
Local Open Scope Z_scope.
Lemma red_flag_zero t code:RedFlag t code->code=0->IsRed t=false.
Proof. unfold RedFlag;destruct(IsRed t);cbn;intros;congruence. Qed.
Lemma red_flag_nonzero t code:RedFlag t code->code<>0->IsRed t=true.
Proof. unfold RedFlag;destruct(IsRed t);cbn;intros;congruence. Qed.
Lemma red_present t:IsRed t=true->Present t.
Proof. destruct t;cbn[IsRed Color Present];intuition discriminate. Qed.
Lemma rotate_left_present t:Present t->Present(RotateLeft t).
Proof. destruct t;[cbn;auto|destruct t2;cbn[RotateLeft Present];discriminate]. Qed.
Lemma rotate_right_present t:Present t->Present(RotateRight t).
Proof. destruct t;[cbn;auto|destruct t1;cbn[RotateRight Present];discriminate]. Qed.
Lemma root_flip t:Root(FlipColors t)=Root t.
Proof. destruct t;[reflexivity|destruct t1;destruct t2;reflexivity]. Qed.
Lemma first_rotate t:IsRed(Right t)=true->IsRed(Left t)=false->First t=RotateLeft t.
Proof. intros Hr Hl;unfold First;rewrite Hr,Hl;reflexivity. Qed.
Lemma first_no_right t:IsRed(Right t)=false->First t=t.
Proof. intros H;unfold First;rewrite H;reflexivity. Qed.
Lemma first_red_left t:IsRed(Left t)=true->First t=t.
Proof. intros H;unfold First;rewrite H;destruct(IsRed(Right t));reflexivity. Qed.
Lemma second_rotate t:IsRed(Left(First t))=true->IsRed(Left(Left(First t)))=true->Second t=RotateRight(First t).
Proof. intros Hl Hll;unfold Second;rewrite Hl,Hll;reflexivity. Qed.
Lemma second_no_left t:IsRed(Left(First t))=false->Second t=First t.
Proof. intros H;unfold Second;rewrite H;reflexivity. Qed.
Lemma second_no_leftleft t:IsRed(Left(Left(First t)))=false->Second t=First t.
Proof. intros H;unfold Second;rewrite H;destruct(IsRed(Left(First t)));reflexivity. Qed.
Lemma fixup_stages t:Fixup t=if andb(IsRed(Left(Second t)))(IsRed(Right(Second t)))then FlipColors(Second t)else Second t.
Proof. reflexivity. Qed.
Lemma fixup_flip t:IsRed(Left(Second t))=true->IsRed(Right(Second t))=true->Fixup t=FlipColors(Second t).
Proof. intros Hl Hr;rewrite fixup_stages,Hl,Hr;reflexivity. Qed.
Lemma fixup_no_left t:IsRed(Left(Second t))=false->Fixup t=Second t.
Proof. intros H;rewrite fixup_stages,H;reflexivity. Qed.
Lemma fixup_no_right t:IsRed(Right(Second t))=false->Fixup t=Second t.
Proof. intros H;rewrite fixup_stages,H;destruct(IsRed(Left(Second t)));reflexivity. Qed.
Ltac red_flags:=
 repeat match goal with H:RedFlag ?t ?code|-_=>
 unfold RedFlag in H;destruct(IsRed t)eqn:?;cbn in H end;
 try solve[exfalso;lia].
Lemma count_fixup t:Count(Fixup t)=Count t.
Proof. unfold Count;rewrite fixup_size;reflexivity. Qed.
Lemma count_nonnegative t:0<=Count t.
Proof. unfold Count;lia. Qed.
Lemma advance_bounds t x fresh:fresh<=Advance t x fresh<=fresh+1.
Proof. unfold Advance,Count;pose proof(insert_size_bounds t x fresh);lia. Qed.
Lemma insert_prepared t x fresh:Insert t x fresh=Fixup(Prepared t x fresh).
Proof.
 destruct t as[|i k c l r];cbn[Insert Prepared];[reflexivity|].
 destruct(Z.ltb x k), (Z.ltb k x);reflexivity.
Qed.
Lemma prepared_left t x fresh:Present t->x<Key t->
 Prepared t x fresh=SetLeft t(Insert(Left t)x fresh).
Proof.
 destruct t as[|i k c l r];cbn[Present Key Prepared SetLeft Left];intros Hp Hx;[contradiction|].
 assert(Z.ltb x k=true)as Hlt by(apply Z.ltb_lt;assumption);rewrite Hlt;reflexivity.
Qed.
Lemma prepared_right t x fresh:Present t->Key t<x->
 Prepared t x fresh=SetRight t(Insert(Right t)x fresh).
Proof.
 destruct t as[|i k c l r];cbn[Present Key Prepared SetRight Right];intros Hp Hx;[contradiction|].
 assert(Z.ltb x k=false)as Hlt by(apply Z.ltb_ge;lia).
 assert(Z.ltb k x=true)as Hgt by(apply Z.ltb_lt;lia);rewrite Hlt,Hgt;reflexivity.
Qed.
Lemma prepared_equal t x fresh:Present t->x=Key t->Prepared t x fresh=t.
Proof.
 destruct t as[|i k c l r];cbn[Present Key Prepared];intros Hp Hx;[contradiction|].
 subst x;rewrite Z.ltb_irrefl;reflexivity.
Qed.
Lemma advance_left t x fresh:Present t->x<Key t->Advance t x fresh=Advance(Left t)x fresh.
Proof.
 intros Hp Hx;unfold Advance;rewrite insert_prepared,count_fixup,prepared_left by assumption.
 destruct t;[contradiction|];unfold Count;cbn[SetLeft Left Size];rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add;lia.
Qed.
Lemma advance_right t x fresh:Present t->Key t<x->Advance t x fresh=Advance(Right t)x fresh.
Proof.
 intros Hp Hx;unfold Advance;rewrite insert_prepared,count_fixup,prepared_right by assumption.
 destruct t;[contradiction|];unfold Count;cbn[SetRight Right Size];rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add;lia.
Qed.
Lemma advance_equal t x fresh:Present t->x=Key t->Advance t x fresh=fresh.
Proof.
 intros Hp Hx;unfold Advance;rewrite insert_prepared,count_fixup,prepared_equal by assumption;lia.
Qed.
Lemma advance_empty x fresh:Advance Empty x fresh=fresh+1.
Proof. unfold Advance,Count;cbn[Insert Size];lia. Qed.
