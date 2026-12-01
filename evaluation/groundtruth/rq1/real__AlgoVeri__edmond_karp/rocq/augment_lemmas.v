Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia Coq.setoid_ring.Ring.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib flow_lemmas cut_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma indicator_same x:Indicator x x=1.
Proof. unfold Indicator;destruct(Z.eq_dec x x);congruence. Qed.
Lemma indicator_different x y:x<>y->Indicator x y=0.
Proof. intro H;unfold Indicator;destruct(Z.eq_dec x y);congruence. Qed.
Lemma indicator_sum nodes x:NoDup nodes->In x nodes->ZSum nodes(fun y=>Indicator y x)=1.
Proof. intros Hnd Hx;apply zsum_delta;assumption. Qed.
Lemma zsum_scale nodes f c:ZSum nodes(fun x=>c*f x)=c*ZSum nodes f.
Proof. induction nodes;cbn[ZSum];[ring|rewrite IHnodes;ring]. Qed.
Lemma push_skew nodes net x y amount:Skew nodes net->Skew nodes(Push net x y amount).
Proof.
  intros Hskew u v Hu Hv;unfold Push;rewrite(Hskew u v Hu Hv);ring.
Qed.
Lemma push_forward net x y amount:x<>y->Push net x y amount x y=net x y+amount.
Proof.
  intro Hne;unfold Push;rewrite !indicator_same,!indicator_different by congruence;ring.
Qed.
Lemma push_reverse net x y amount:x<>y->Push net x y amount y x=net y x-amount.
Proof.
  intro Hne;unfold Push;rewrite !indicator_same,!indicator_different by congruence;ring.
Qed.
Lemma push_away net x y amount u v:(u<>x\/v<>y)->(u<>y\/v<>x)->Push net x y amount u v=net u v.
Proof.
  intros Hforward Hreverse;unfold Push.
  assert(Hf:Indicator u x*Indicator v y=0).
  { destruct Hforward as[Hux|Hvy];[rewrite(indicator_different u x Hux)|rewrite(indicator_different v y Hvy)];ring. }
  assert(Hr:Indicator u y*Indicator v x=0).
  { destruct Hreverse as[Huy|Hvx];[rewrite(indicator_different u y Huy)|rewrite(indicator_different v x Hvx)];ring. }
  rewrite Hf,Hr;ring.
Qed.
Lemma push_admissible nodes cap net x y amount:
  Admissible nodes cap net->In x nodes->In y nodes->x<>y->
  0<=amount<=Residual cap net x y->Admissible nodes cap(Push net x y amount).
Proof.
  intros[Hskew Hbound]Hx Hy Hne Hamount;split;[apply push_skew;exact Hskew|].
  intros u v Hu Hv.
  assert(Hf:(u=x/\v=y)\/(u<>x\/v<>y)).
  { destruct(Z.eq_dec u x);destruct(Z.eq_dec v y);tauto. }
  destruct Hf as[[Hux Hvy]|Hf].
  - subst u v;rewrite push_forward by exact Hne;unfold Residual in Hamount;lia.
  - assert(Hr:(u=y/\v=x)\/(u<>y\/v<>x)).
    { destruct(Z.eq_dec u y);destruct(Z.eq_dec v x);tauto. }
    destruct Hr as[[Huy Hvx]|Hr].
    + subst u v;rewrite push_reverse by exact Hne;pose proof(Hbound y x Hy Hx);lia.
    + rewrite push_away by assumption;apply Hbound;assumption.
Qed.
Lemma push_divergence nodes net x y amount u:NoDup nodes->In x nodes->In y nodes->
  Divergence nodes(Push net x y amount)u=Divergence nodes net u+amount*(Indicator u x-Indicator u y).
Proof.
  intros Hnd Hx Hy;unfold Divergence,Push.
  rewrite zsum_add.
  assert(Hpoint:ZSum nodes(fun v=>amount*(Indicator u x*Indicator v y-Indicator u y*Indicator v x))=
    amount*(Indicator u x*ZSum nodes(fun v=>Indicator v y)-Indicator u y*ZSum nodes(fun v=>Indicator v x))).
  { rewrite zsum_scale,zsum_sub,!zsum_scale;ring. }
  rewrite Hpoint,!indicator_sum by assumption;ring.
Qed.
Lemma back_path_transfer cap net net' amount vertices:
  (forall u v,In u vertices->In v vertices->net' u v=net u v)->
  PositiveBackPath cap net amount vertices->PositiveBackPath cap net' amount vertices.
Proof.
  revert net net';induction vertices as[|y tail IH];intros net net' Heq Hpath;[exact I|].
  destruct tail as[|x tail];[exact I|].
  destruct Hpath as[Hedge Hpath];split.
  - unfold Residual;rewrite Heq by(simpl;auto);exact Hedge.
  - apply IH with(net:=net);[intros u v Hu Hv;apply Heq;simpl;auto|exact Hpath].
Qed.
Lemma augment_back_admissible nodes cap net amount vertices:
  Admissible nodes cap net->0<=amount->NoDup vertices->incl vertices nodes->
  PositiveBackPath cap net amount vertices->Admissible nodes cap(AugmentBack net amount vertices).
Proof.
  revert net;induction vertices as[|y tail IH];intros net Hadmissible Hnon Hnd Hincl Hpath;[exact Hadmissible|].
  destruct tail as[|x tail];[exact Hadmissible|].
  inversion Hnd as[|? ? Hfresh Htail];subst;destruct Hpath as[Hedge Hpath].
  assert(Hneq:x<>y)by(intro Heq;subst x;apply Hfresh;simpl;auto).
  assert(Hx:In x nodes)by(apply Hincl;simpl;auto).
  assert(Hy:In y nodes)by(apply Hincl;simpl;auto).
  change(Admissible nodes cap(AugmentBack(Push net x y amount)amount(x::tail))).
  apply IH.
  - eapply push_admissible;[exact Hadmissible|exact Hx|exact Hy|exact Hneq|lia].
  - exact Hnon.
  - exact Htail.
  - intros u Hu;apply Hincl;simpl;auto.
  - eapply back_path_transfer;[|exact Hpath].
    intros u v Hu Hv;apply push_away;[right|left];intro Heq;subst;contradiction.
Qed.
Lemma augment_back_divergence nodes net amount vertices end_vertex u:
  NoDup nodes->vertices<>[]->incl vertices nodes->last vertices 0=end_vertex->
  Divergence nodes(AugmentBack net amount vertices)u=
    Divergence nodes net u+amount*(Indicator u end_vertex-Indicator u(hd 0 vertices)).
Proof.
  revert net;induction vertices as[|y tail IH];intros net Hnd Hnot Hincl Hend;[contradiction|].
  destruct tail as[|x tail].
  - cbn[last]in Hend;subst end_vertex;cbn[AugmentBack hd];ring.
  - change(Divergence nodes(AugmentBack(Push net x y amount)amount(x::tail))u=
      Divergence nodes net u+amount*(Indicator u end_vertex-Indicator u y)).
    rewrite IH.
    + rewrite push_divergence;[cbn[hd];ring|exact Hnd|apply Hincl;simpl;auto|apply Hincl;simpl;auto].
    + exact Hnd.
    + discriminate.
    + intros v Hv;apply Hincl;simpl;auto.
    + exact Hend.
Qed.
Lemma augment_back_feasible nodes cap s t net amount vertices:
  NoDup nodes->NetFeasible nodes cap s t net->0<=amount->NoDup vertices->
  incl vertices nodes->hd 0 vertices=t->last vertices 0=s->vertices<>[]->
  PositiveBackPath cap net amount vertices->
  NetFeasible nodes cap s t(AugmentBack net amount vertices).
Proof.
  intros Hnodes[Hskew[Hbound Hconserve]]Hnon Hnd Hincl Hhead Hlast Hnot Hpath.
  destruct(augment_back_admissible nodes cap net amount vertices(conj Hskew Hbound)Hnon Hnd Hincl Hpath)as[Hskew' Hbound'].
  split;[exact Hskew'|split;[exact Hbound'|]].
  intros u Hu Hs Ht;rewrite augment_back_divergence with(end_vertex:=s)by assumption.
  rewrite Hhead,Hconserve by assumption;rewrite !indicator_different by assumption;ring.
Qed.
Lemma augment_back_value nodes net s t amount vertices:
  NoDup nodes->incl vertices nodes->hd 0 vertices=t->last vertices 0=s->vertices<>[]->s<>t->
  Divergence nodes(AugmentBack net amount vertices)s=Divergence nodes net s+amount.
Proof.
  intros Hnd Hincl Hhead Hlast Hnot Hne.
  rewrite augment_back_divergence with(end_vertex:=s)by assumption.
  rewrite Hhead,indicator_same,indicator_different by assumption;ring.
Qed.

Print Assumptions indicator_same.
Print Assumptions indicator_different.
Print Assumptions indicator_sum.
Print Assumptions zsum_scale.
Print Assumptions push_skew.
Print Assumptions push_forward.
Print Assumptions push_reverse.
Print Assumptions push_away.
Print Assumptions push_admissible.
Print Assumptions push_divergence.
Print Assumptions back_path_transfer.
Print Assumptions augment_back_admissible.
Print Assumptions augment_back_divergence.
Print Assumptions augment_back_feasible.
Print Assumptions augment_back_value.
