Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Export vc_support.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Import math_audit.
Import ListNotations.
Local Open Scope Z_scope.
Lemma advance_count t x:Advance t x(Count t)=Count(Insert t x(Count t)).
Proof. unfold Advance;lia. Qed.
Lemma count_blacken t:Count(Blacken t)=Count t.
Proof. unfold Blacken,Count;rewrite set_color_size;reflexivity. Qed.
Lemma root_blacken t:Root(Blacken t)=Root t.
Proof. destruct t;reflexivity. Qed.
Lemma count_empty:Count Empty=0.
Proof. reflexivity. Qed.
Lemma flip_present t:Present t->Present(FlipColors t).
Proof. destruct t;[auto|destruct t1;destruct t2;cbn[FlipColors Present];discriminate]. Qed.
Lemma first_present t:Present t->Present(First t).
Proof. unfold First;destruct(andb(IsRed(Right t))(negb(IsRed(Left t))));auto using rotate_left_present. Qed.
Lemma second_present t:Present t->Present(Second t).
Proof. unfold Second;destruct(andb(IsRed(Left(First t)))(IsRed(Left(Left(First t)))));auto using first_present,rotate_right_present. Qed.
Lemma fixup_present t:Present t->Present(Fixup t).
Proof. rewrite fixup_stages;destruct(andb(IsRed(Left(Second t)))(IsRed(Right(Second t))));auto using second_present,flip_present. Qed.
Lemma prepared_present t x fresh:Present t->Present(Prepared t x fresh).
Proof. intros Hp;destruct t as[|idx k c l r];cbn[Prepared];[unfold Present;discriminate|destruct(Z.ltb x k);[|destruct(Z.ltb k x)];unfold Present;discriminate]. Qed.
Lemma insert_present t x fresh:Present(Insert t x fresh).
Proof. destruct t;[unfold Present;discriminate|rewrite insert_prepared;apply fixup_present;apply prepared_present;discriminate]. Qed.
Lemma built_zero keys:Built keys 0=Empty.
Proof. reflexivity. Qed.
Lemma built_end keys i:i=Zlength keys->Built keys i=Build keys.
Proof. intros ->;unfold Built,sublist;rewrite Zlength_correct,Nat2Z.id;cbn[Z.to_nat skipn];rewrite firstn_all;reflexivity. Qed.
Lemma firstn_succ_key keys(pos:nat):(pos<length keys)%nat->
 firstn(S pos)keys=firstn pos keys++[nth pos keys 0].
Proof. revert keys;induction pos as[|pos IH];intros[|x keys] H;cbn in *;try lia;[reflexivity|f_equal;apply IH;lia]. Qed.
Lemma built_step keys i:0<=i<Zlength keys->
 Built keys(i+1)=Blacken(Insert(Built keys i)(Znth i keys 0)(Count(Built keys i))).
Proof.
 intros Hi;unfold Built,Build,sublist;cbn[Z.to_nat skipn].
 replace(Z.to_nat(i+1))with(S(Z.to_nat i))by lia.
 rewrite firstn_succ_key by(rewrite Zlength_correct in Hi;lia).
 rewrite fold_left_app;cbn[fold_left];reflexivity.
Qed.
Lemma final_correct keys x:InsertResult(Build keys)(Final keys x)x/\LLRBT(Final keys x)/\Color(Final keys x)=0.
Proof.
 destruct(array_client_insert_result keys x)as[Hr Hc].
 change(InsertResult(Build keys)(Final keys x)x)in Hr.
 change(Color(Final keys x)=0)in Hc.
 split;[exact Hr|split;[exact(proj1 Hr)|exact Hc]].
Qed.
