Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export move_support.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import delete_lemmas.
Local Open Scope Z_scope.
Lemma count_empty:Count Empty=0.
Proof. reflexivity. Qed.
Lemma root_nonnegative_present t:0<=Root t->Present t.
Proof. destruct t;cbn[Root Present];intros;[lia|discriminate]. Qed.
Lemma left_present_parent t:Present(Left t)->Present t.
Proof. destruct t;cbn[Left];intros;[contradiction|discriminate]. Qed.
Lemma flip_present t:Present t->Present(FlipColors t).
Proof. destruct t;[auto|destruct t1;destruct t2;cbn[FlipColors Present];discriminate]. Qed.
Lemma with_right_present t r:Present t->Present(WithRight t r).
Proof. destruct t;cbn[WithRight];intros;[contradiction|discriminate]. Qed.
Lemma move_left_present t:Present t->Present(MoveRedLeft t).
Proof.
 intros H;unfold MoveRedLeft;destruct(andb _ _);[apply flip_present;apply rotate_left_present;apply with_right_present|];apply flip_present;exact H.
Qed.
Lemma min_shift_present t:Present t->Present(MinShift t).
Proof. unfold MinShift;destruct(andb _ _);auto using move_left_present. Qed.
Lemma count_min_shift t:Count(MinShift t)=Count t.
Proof. unfold MinShift;destruct(andb _ _);[unfold Count;rewrite move_red_left_size|];reflexivity. Qed.
Lemma min_shift_move t:IsRed(Left t)=false->IsRed(Left(Left t))=false->MinShift t=MoveRedLeft t.
Proof. intros Hl Hll;unfold MinShift;rewrite Hl,Hll;reflexivity. Qed.
Lemma min_shift_red_left t:IsRed(Left t)=true->MinShift t=t.
Proof. intros H;unfold MinShift;rewrite H;reflexivity. Qed.
Lemma min_shift_red_leftleft t:IsRed(Left(Left t))=true->MinShift t=t.
Proof. intros H;unfold MinShift;rewrite H;destruct(IsRed(Left t));reflexivity. Qed.
Lemma left_budget t fuel:Present t->Count t<fuel->Count(Left t)<fuel-1.
Proof. destruct t;[contradiction|];unfold Count;cbn[Size Left];rewrite Nat2Z.inj_succ,Nat2Z.inj_add;intros;lia. Qed.
Lemma zfuel_step fuel:0<fuel->Z.to_nat fuel=S(Z.to_nat(fuel-1)).
Proof. intros;lia. Qed.
Lemma delete_min_empty fuel:DeleteMinAt Empty fuel=Empty.
Proof. unfold DeleteMinAt;destruct(Z.to_nat fuel);reflexivity. Qed.
Lemma delete_min_leaf t fuel:Left t=Empty->Count t<fuel->DeleteMinAt t fuel=Empty.
Proof.
 destruct t as[|i k c l r];[intros;apply delete_min_empty|];cbn[Left];intros -> Hfuel.
 assert(Hpositive:0<fuel)by(pose proof(count_nonnegative(Node i k c Empty r));lia).
 unfold DeleteMinAt;rewrite(zfuel_step fuel Hpositive);reflexivity.
Qed.
Lemma delete_min_step t fuel:Present(Left t)->Count t<fuel->DeleteMinAt t fuel=Fixup(MinPrepared t fuel).
Proof.
 intros Hp Hfuel;assert(Hpositive:0<fuel)by(pose proof(count_nonnegative t);lia).
 unfold DeleteMinAt,MinPrepared;rewrite(zfuel_step fuel Hpositive).
 destruct t as[|i k c l r];[contradiction|];destruct l;[contradiction|reflexivity].
Qed.
Lemma root_with_left t l:Root(WithLeft t l)=Root t.
Proof. destruct t;reflexivity. Qed.
Lemma count_with_left t l:Present t->Count(WithLeft t l)=Count t-Count(Left t)+Count l.
Proof. destruct t;[contradiction|];unfold Count;cbn[WithLeft Left Size];rewrite !Nat2Z.inj_succ,!Nat2Z.inj_add;intros;lia. Qed.
Lemma min_prepared_delta t fuel:Present(MinShift t)->
 Count t-Count(MinPrepared t fuel)=Count(Left(MinShift t))-Count(DeleteMinAt(Left(MinShift t))(fuel-1)).
Proof. intros H;unfold MinPrepared;rewrite(count_with_left _ _ H),count_min_shift;lia. Qed.
