Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib flow_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma skew_total_zero nodes net:Skew nodes net->ZSum nodes(fun x=>Divergence nodes net x)=0.
Proof.
  intro Hskew;unfold Divergence.
  pose proof(zsum_swap nodes nodes net)as Hswap.
  assert(Hnegative:ZSum nodes(fun y=>ZSum nodes(fun x=>net x y))= -ZSum nodes(fun y=>ZSum nodes(net y))).
  { rewrite <-zsum_neg;apply zsum_ext;intros y Hy;rewrite <-zsum_neg;apply zsum_ext;intros x Hx;apply Hskew;assumption. }
  lia.
Qed.
Lemma internal_flux_zero nodes net (inside:Z->bool):Skew nodes net->
  ZSum nodes(fun x=>ZSum nodes(fun y=>if inside x then if inside y then net x y else 0 else 0))=0.
Proof.
  intro Hskew;apply skew_total_zero.
  intros x y Hx Hy;destruct(inside x);destruct(inside y);cbn;[apply Hskew;assumption|lia|lia|lia].
Qed.
Lemma divergence_cut_identity nodes net (inside:Z->bool):Skew nodes net->
  ZSum nodes(fun x=>if inside x then Divergence nodes net x else 0)=CutFlux nodes net inside.
Proof.
  intro Hskew.
  assert(Hdecompose:ZSum nodes(fun x=>if inside x then Divergence nodes net x else 0)=
    ZSum nodes(fun x=>ZSum nodes(fun y=>if inside x then if inside y then net x y else 0 else 0))+
    CutFlux nodes net inside).
  { unfold CutFlux;rewrite <-zsum_add;apply zsum_ext;intros x Hx;destruct(inside x);cbn.
    - unfold Divergence;rewrite <-zsum_add;apply zsum_ext;intros y Hy;destruct(inside y);lia.
    - rewrite zsum_zero;lia. }
  rewrite internal_flux_zero in Hdecompose by exact Hskew;lia.
Qed.
Lemma cut_value nodes cap s t net (inside:Z->bool):
  NoDup nodes->In s nodes->NetFeasible nodes cap s t net->inside s=true->inside t=false->
  CutFlux nodes net inside=Divergence nodes net s.
Proof.
  intros Hnd Hs[Hskew[Hbound Hconserve]]His Hit.
  rewrite <-divergence_cut_identity by exact Hskew.
  transitivity(ZSum nodes(fun x=>if Z.eq_dec x s then Divergence nodes net s else 0)).
  - apply zsum_ext;intros x Hx;destruct(Z.eq_dec x s)as[->|Hne];[rewrite His;reflexivity|].
    destruct(Z.eq_dec x t)as[->|Hnt];[rewrite Hit;reflexivity|].
    rewrite Hconserve by assumption;destruct(inside x);reflexivity.
  - apply zsum_delta;assumption.
Qed.
Lemma cut_flux_le nodes first second (inside:Z->bool):
  (forall x y,In x nodes->In y nodes->first x y<=second x y)->
  CutFlux nodes first inside<=CutFlux nodes second inside.
Proof.
  intro Hle;apply zsum_le;intros x Hx;destruct(inside x);[apply zsum_le;intros y Hy;destruct(inside y);[lia|apply Hle;assumption]|lia].
Qed.
Lemma closed_cut_saturated nodes cap net (inside:Z->bool):CutClosed nodes cap net inside->
  CutFlux nodes net inside=CutFlux nodes cap inside.
Proof.
  intro Hclosed;apply zsum_ext;intros x Hx;destruct(inside x)eqn:Hix;[|reflexivity].
  apply zsum_ext;intros y Hy;destruct(inside y)eqn:Hiy;[reflexivity|].
  pose proof(Hclosed x y Hx Hy Hix Hiy)as Hzero;unfold Residual in Hzero;lia.
Qed.
Lemma closed_cut_maximum nodes cap s t net (inside:Z->bool):
  NoDup nodes->In s nodes->
  (forall x y,In x nodes->In y nodes->0<=cap x y)->
  NetFeasible nodes cap s t net->inside s=true->inside t=false->CutClosed nodes cap net inside->
  MaximumValue nodes cap s t(Divergence nodes net s).
Proof.
  intros Hnd Hs Hnonnegative Hnet His Hit Hclosed.
  exists(Directed net);split;[apply directed_feasible;assumption|split].
  - apply directed_balance;[exact(proj1 Hnet)|exact Hs].
  - intros other Hother.
    pose proof(net_of_feasible _ _ _ _ _ Hother)as Hothernet.
    pose proof(cut_value nodes cap s t(NetOf other)inside Hnd Hs Hothernet His Hit)as Hothercut.
    pose proof(cut_value nodes cap s t net inside Hnd Hs Hnet His Hit)as Hcut.
    pose proof(closed_cut_saturated nodes cap net inside Hclosed)as Hsat.
    pose proof(cut_flux_le nodes(NetOf other)cap inside(proj1(proj2 Hothernet)))as Hupper.
    unfold Balance,Divergence,NetOf in *;lia.
Qed.
Lemma residual_nonnegative nodes cap s t net x y:
  NetFeasible nodes cap s t net->In x nodes->In y nodes->0<=Residual cap net x y.
Proof. intros[Hskew[Hbound Hconserve]]Hx Hy;pose proof(Hbound x y Hx Hy);unfold Residual;lia. Qed.
Lemma residual_closed_cut nodes cap s t net (inside:Z->bool):
  NetFeasible nodes cap s t net->
  (forall x y,In x nodes->In y nodes->inside x=true->0<Residual cap net x y->inside y=true)->
  CutClosed nodes cap net inside.
Proof.
  intros Hnet Hreach x y Hx Hy Hix Hiy.
  pose proof(residual_nonnegative _ _ _ _ _ _ _ Hnet Hx Hy)as Hnonnegative.
  destruct(Z_lt_ge_dec 0(Residual cap net x y))as[Hpositive|Hnonpositive];[pose proof(Hreach x y Hx Hy Hix Hpositive);congruence|lia].
Qed.
Lemma zero_net_feasible nodes cap s t:
  (forall x y,In x nodes->In y nodes->0<=cap x y)->NetFeasible nodes cap s t(fun _ _=>0).
Proof.
  intro Hcap;split;[intros x y Hx Hy;lia|split;[exact Hcap|]].
  intros x Hx Hs Ht;apply zsum_zero.
Qed.

Print Assumptions skew_total_zero.
Print Assumptions internal_flux_zero.
Print Assumptions divergence_cut_identity.
Print Assumptions cut_value.
Print Assumptions cut_flux_le.
Print Assumptions closed_cut_saturated.
Print Assumptions closed_cut_maximum.
Print Assumptions residual_nonnegative.
Print Assumptions residual_closed_cut.
Print Assumptions zero_net_feasible.
