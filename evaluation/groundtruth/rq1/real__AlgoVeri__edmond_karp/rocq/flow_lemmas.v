Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zsum_ext xs f g:(forall x,In x xs->f x=g x)->ZSum xs f=ZSum xs g.
Proof. induction xs as[|x xs IH];cbn[ZSum];intro H;[reflexivity|rewrite H by(simpl;auto);f_equal;apply IH;intros;apply H;simpl;auto]. Qed.
Lemma zsum_add xs f g:ZSum xs(fun x=>f x+g x)=ZSum xs f+ZSum xs g.
Proof. induction xs;cbn[ZSum];lia. Qed.
Lemma zsum_sub xs f g:ZSum xs(fun x=>f x-g x)=ZSum xs f-ZSum xs g.
Proof. induction xs;cbn[ZSum];lia. Qed.
Lemma zsum_neg xs f:ZSum xs(fun x=> -f x)= -ZSum xs f.
Proof. induction xs;cbn[ZSum];lia. Qed.
Lemma zsum_zero xs:ZSum xs(fun _=>0)=0.
Proof. induction xs;cbn[ZSum];lia. Qed.
Lemma zsum_nonnegative xs f:(forall x,In x xs->0<=f x)->0<=ZSum xs f.
Proof.
  induction xs as[|x xs IH];cbn[ZSum];intro H;[lia|].
  assert(Hx:0<=f x)by(apply H;simpl;auto).
  assert(Htail:0<=ZSum xs f)by(apply IH;intros;apply H;simpl;auto);lia.
Qed.
Lemma zsum_le xs f g:(forall x,In x xs->f x<=g x)->ZSum xs f<=ZSum xs g.
Proof.
  induction xs as[|x xs IH];cbn[ZSum];intro H;[lia|].
  assert(Hx:f x<=g x)by(apply H;simpl;auto).
  assert(Htail:ZSum xs f<=ZSum xs g)by(apply IH;intros;apply H;simpl;auto);lia.
Qed.
Lemma zsum_bound xs f bound:(forall x,In x xs->0<=f x<=bound)->0<=ZSum xs f<=Z.of_nat(length xs)*bound.
Proof.
  induction xs as[|x xs IH];cbn[ZSum length];intro H;[lia|].
  assert(Hx:0<=f x<=bound)by(apply H;simpl;auto).
  assert(Htail:0<=ZSum xs f<=Z.of_nat(length xs)*bound)by(apply IH;intros;apply H;simpl;auto).
  rewrite Nat2Z.inj_succ;nia.
Qed.
Lemma zsum_swap xs ys f:ZSum xs(fun x=>ZSum ys(f x))=ZSum ys(fun y=>ZSum xs(fun x=>f x y)).
Proof.
  induction xs as[|x xs IH];cbn[ZSum];[symmetry;apply zsum_zero|].
  rewrite zsum_add;rewrite IH;reflexivity.
Qed.
Lemma zsum_delta xs s value:NoDup xs->In s xs->ZSum xs(fun x=>if Z.eq_dec x s then value else 0)=value.
Proof.
  induction xs as[|x xs IH];cbn[ZSum];intros Hnd Hin;[contradiction|].
  inversion Hnd as[|? ? Hnot Htail];subst.
  destruct(Z.eq_dec x s)as[Heq|Hne].
  - subst x;assert(Hz:ZSum xs(fun x=>if Z.eq_dec x s then value else 0)=0).
    { transitivity(ZSum xs(fun _=>0));[apply zsum_ext;intros y Hy;destruct(Z.eq_dec y s);[subst y;contradiction|reflexivity]|apply zsum_zero]. }
    lia.
  - destruct Hin as[Hin|Hin];[congruence|rewrite IH by assumption;lia].
Qed.
Lemma positive_difference a:Z.max a 0-Z.max(-a)0=a.
Proof. destruct(Z_le_gt_dec 0 a);[rewrite Z.max_l,Z.max_r by lia|rewrite Z.max_r,Z.max_l by lia];lia. Qed.
Lemma directed_balance nodes net:Skew nodes net->forall x,In x nodes->Balance nodes(Directed net)x=Divergence nodes net x.
Proof.
  intros Hskew x Hx;unfold Balance,Divergence;apply zsum_ext;intros y Hy;unfold Directed.
  rewrite(Hskew y x Hy Hx);apply positive_difference.
Qed.
Lemma directed_feasible nodes cap s t net:
  (forall x y,In x nodes->In y nodes->0<=cap x y)->NetFeasible nodes cap s t net->
  Feasible nodes cap s t(Directed net).
Proof.
  intros Hcap[Hskew[Hupper Hconserve]];split.
  - intros x y Hx Hy;unfold Directed;split;[apply Z.le_max_r|apply Z.max_lub;[apply Hupper|apply Hcap];assumption].
  - intros x Hx Hs Ht;rewrite directed_balance by assumption;apply Hconserve;assumption.
Qed.
Lemma net_of_feasible nodes cap s t f:Feasible nodes cap s t f->NetFeasible nodes cap s t(NetOf f).
Proof.
  intros[Hbound Hconserve];split;[intros x y Hx Hy;unfold NetOf;lia|split].
  - intros x y Hx Hy;unfold NetOf;pose proof(Hbound x y Hx Hy);pose proof(Hbound y x Hy Hx);lia.
  - intros x Hx Hs Ht;apply Hconserve;assumption.
Qed.

Print Assumptions zsum_ext.
Print Assumptions zsum_add.
Print Assumptions zsum_sub.
Print Assumptions zsum_neg.
Print Assumptions zsum_zero.
Print Assumptions zsum_nonnegative.
Print Assumptions zsum_le.
Print Assumptions zsum_bound.
Print Assumptions zsum_swap.
Print Assumptions zsum_delta.
Print Assumptions positive_difference.
Print Assumptions directed_balance.
Print Assumptions directed_feasible.
Print Assumptions net_of_feasible.
