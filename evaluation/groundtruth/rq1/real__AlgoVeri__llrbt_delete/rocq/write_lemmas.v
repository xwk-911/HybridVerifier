Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import vc_support math_audit.
Import ListNotations.
Local Open Scope Z_scope.
Definition Splice(old:list Z)(pos:nat)(xs:list Z):list Z:=
 firstn pos old++xs++skipn(pos+length xs)old.
Lemma written_splice old start xs:0<=start->Written old start xs=Splice old(Z.to_nat start)xs.
Proof.
 intros H;unfold Written,Splice,sublist;cbn[Z.to_nat skipn].
 rewrite !Zlength_correct,Nat2Z.id,firstn_all,Z2Nat.inj_add by lia.
 rewrite Nat2Z.id;reflexivity.
Qed.
Lemma splice_length:forall pos old xs,(pos+length xs<=length old)%nat->length(Splice old pos xs)=length old.
Proof.
 intros pos old xs H;unfold Splice;rewrite !length_app,length_firstn,length_skipn;lia.
Qed.
Lemma splice_nil old pos:Splice old pos []=old.
Proof. unfold Splice;cbn[length app];rewrite Nat.add_0_r,firstn_skipn;reflexivity. Qed.
Lemma splice_concat:forall pos old xs ys,(pos+length xs+length ys<=length old)%nat->
 Splice(Splice old pos xs)(pos+length xs)ys=Splice old pos(xs++ys).
Proof.
 induction pos as[|pos IH];intros old xs ys H.
 - unfold Splice;cbn[firstn Nat.add app].
   rewrite firstn_app,firstn_all,Nat.sub_diag;cbn[firstn];rewrite app_nil_r.
   rewrite skipn_app,skipn_all2 by lia.
   replace(length xs+length ys-length xs)%nat with(length ys)by lia.
   cbn[app];rewrite skipn_skipn,length_app.
   replace(length ys+length xs)%nat with(length xs+length ys)%nat by lia;rewrite app_assoc;reflexivity.
 - destruct old as[|a old];cbn[length]in H;[lia|].
   change(a::Splice(Splice old pos xs)(pos+length xs)ys=a::Splice old pos(xs++ys)).
   f_equal;apply IH;lia.
Qed.
Lemma replace_nth_splice:forall pos old x,(pos<length old)%nat->replace_nth pos old x=Splice old pos[x].
Proof.
 induction pos as[|pos IH];intros[|a old]x H;cbn[length]in H;try lia.
 - reflexivity.
 - change(a::replace_nth pos old x=a::Splice old pos[x]);f_equal;apply IH;lia.
Qed.
Lemma written_length old start xs:0<=start->start+Zlength xs<=Zlength old->Zlength(Written old start xs)=Zlength old.
Proof.
 intros Hs Hb;rewrite written_splice by assumption;rewrite !Zlength_correct;f_equal;apply splice_length.
 rewrite !Zlength_correct in Hb;lia.
Qed.
Lemma written_nil old start:0<=start->Written old start []=old.
Proof. intros;rewrite written_splice by assumption;apply splice_nil. Qed.
Lemma written_concat old start xs ys:0<=start->start+Zlength xs+Zlength ys<=Zlength old->
 Written(Written old start xs)(start+Zlength xs)ys=Written old start(xs++ys).
Proof.
 intros Hs Hb;repeat rewrite written_splice by(rewrite ?Zlength_correct in *;lia).
 rewrite Z2Nat.inj_add by(rewrite ?Zlength_correct in *;lia).
 rewrite Zlength_correct,Nat2Z.id;apply splice_concat;rewrite !Zlength_correct in Hb;lia.
Qed.
Lemma written_single old start x:0<=start<Zlength old->replace_Znth start x old=Written old start[x].
Proof.
 intros H;unfold replace_Znth;rewrite written_splice by lia;apply replace_nth_splice.
 rewrite Zlength_correct in H;lia.
Qed.
Lemma written_snoc old start xs x:0<=start->start+Zlength xs<Zlength old->
 replace_Znth(start+Zlength xs)x(Written old start xs)=Written old start(xs++[x]).
Proof.
 intros Hs Hb;rewrite written_single.
 - rewrite written_concat;[reflexivity|assumption|rewrite Zlength_cons,Zlength_nil;lia].
 - rewrite written_length by(rewrite ?Zlength_correct in *;lia);rewrite ?Zlength_correct in *;lia.
Qed.
Lemma count_node tree:Present tree->Count tree=1+Count(Left tree)+Count(Right tree).
Proof. destruct tree;intros H;[contradiction|];unfold Count;cbn[Size Left Right];rewrite Nat2Z.inj_succ,Nat2Z.inj_add;lia. Qed.
Lemma count_positive tree:Present tree->1<=Count tree.
Proof. intros H;rewrite count_node by assumption;pose proof(count_nonnegative(Left tree));pose proof(count_nonnegative(Right tree));lia. Qed.
Lemma preorder_zlength tree:Zlength(Preorder tree)=2*Count tree.
Proof. rewrite Zlength_correct,preorder_length;unfold Count;rewrite Nat2Z.inj_mul;reflexivity. Qed.
