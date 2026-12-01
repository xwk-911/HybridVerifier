Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib flow_lemmas cut_lemmas augment_lemmas bounds_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma back_path_monotone cap net vertices first second:first<=second->
  PositiveBackPath cap net second vertices->PositiveBackPath cap net first vertices.
Proof.
  induction vertices as[|y tail IH];intros Hle Hpath;[exact I|].
  destruct tail as[|x tail];[exact I|];destruct Hpath as[Hedge Hpath];split;[lia|apply IH;assumption].
Qed.
Lemma bottleneck_positive cap net vertices:PositiveBackPath cap net 1 vertices->1<=Bottleneck cap net vertices.
Proof.
  induction vertices as[|y tail IH];intro Hpath;[cbn[Bottleneck];lia|].
  destruct tail as[|x tail];[cbn[Bottleneck];lia|].
  destruct Hpath as[Hedge Hpath];change(1<=Z.min(Residual cap net x y)(Bottleneck cap net(x::tail))).
  apply Z.min_glb;[exact Hedge|apply IH;exact Hpath].
Qed.
Lemma bottleneck_limit cap net vertices:PositiveBackPath cap net(Bottleneck cap net vertices)vertices.
Proof.
  induction vertices as[|y tail IH];[exact I|].
  destruct tail as[|x tail];[exact I|].
  change(Z.min(Residual cap net x y)(Bottleneck cap net(x::tail))<=Residual cap net x y /\
    PositiveBackPath cap net(Z.min(Residual cap net x y)(Bottleneck cap net(x::tail)))(x::tail)).
  split;[apply Z.le_min_l|eapply back_path_monotone;[apply Z.le_min_r|exact IH]].
Qed.
Lemma bottleneck_signed64 cap net vertices:Bottleneck cap net vertices<=9223372036854775807.
Proof.
  induction vertices as[|y tail IH];[cbn[Bottleneck];lia|].
  destruct tail as[|x tail];[cbn[Bottleneck];lia|].
  change(Z.min(Residual cap net x y)(Bottleneck cap net(x::tail))<=9223372036854775807).
  pose proof(Z.le_min_r(Residual cap net x y)(Bottleneck cap net(x::tail)));lia.
Qed.
Lemma minimum_branch current edge:
  (if Z.ltb edge current then edge else current)=Z.min current edge.
Proof. destruct(Z.ltb edge current)eqn:Hlt;[apply Z.ltb_lt in Hlt;rewrite Z.min_r by lia|apply Z.ltb_ge in Hlt;rewrite Z.min_l by lia];reflexivity. Qed.
Lemma scan_minimum_eq cap net vertices initial:initial<=9223372036854775807->
  ScanMinimum cap net initial vertices=Z.min initial(Bottleneck cap net vertices).
Proof.
  revert initial;induction vertices as[|y tail IH];intros initial Hinitial.
  - cbn[ScanMinimum Bottleneck];rewrite Z.min_l by exact Hinitial;reflexivity.
  - destruct tail as[|x tail].
    + cbn[ScanMinimum Bottleneck];rewrite Z.min_l by exact Hinitial;reflexivity.
    + change(ScanMinimum cap net(Z.min initial(Residual cap net x y))(x::tail)=
        Z.min initial(Z.min(Residual cap net x y)(Bottleneck cap net(x::tail)))).
      rewrite IH by(pose proof(Z.le_min_l initial(Residual cap net x y));lia).
      rewrite Z.min_assoc;reflexivity.
Qed.
Lemma native_minimum_is_bottleneck cap net vertices:
  ScanMinimum cap net 9223372036854775807 vertices=Bottleneck cap net vertices.
Proof. rewrite scan_minimum_eq by lia;rewrite Z.min_r by apply bottleneck_signed64;reflexivity. Qed.
Lemma positive_back_nonempty s t vertices:
  hd 0 vertices=t->last vertices 0=s->s<>t->vertices<>[]->exists y x tail,vertices=y::x::tail.
Proof.
  intros Hhead Hlast Hne Hnot;destruct vertices as[|y tail];[contradiction|].
  destruct tail as[|x tail];[cbn[hd last]in *;congruence|exists y,x,tail;reflexivity].
Qed.
Lemma input_bottleneck_bounds n s t us vs cs net vertices:
  Inputs n s t us vs cs->NetFeasible(Vertices n)(Capacity us vs cs)s t net->
  incl vertices(Vertices n)->hd 0 vertices=t->last vertices 0=s->vertices<>[]->
  PositiveBackPath(Capacity us vs cs)net 1 vertices->
  1<=Bottleneck(Capacity us vs cs)net vertices<=200000.
Proof.
  intros Hinput Hnet Hincl Hhead Hlast Hnot Hpositive.
  split;[apply bottleneck_positive;exact Hpositive|].
  pose proof Hinput as[Hn[Hs[Ht[Hne Hrest]]]].
  destruct(positive_back_nonempty s t vertices Hhead Hlast Hne Hnot)as[y[x[tail Heq]]];subst vertices.
  assert(Hy:Vertex n y)by(apply vertices_member;[lia|apply Hincl;simpl;auto]).
  assert(Hx:Vertex n x)by(apply vertices_member;[lia|apply Hincl;simpl;auto]).
  pose proof(input_residual_bounds n s t us vs cs net x y Hinput(conj(proj1 Hnet)(proj1(proj2 Hnet)))Hx Hy)as Hbound.
  change(Z.min(Residual(Capacity us vs cs)net x y)(Bottleneck(Capacity us vs cs)net(x::tail))<=200000).
  pose proof(Z.le_min_l(Residual(Capacity us vs cs)net x y)(Bottleneck(Capacity us vs cs)net(x::tail)));lia.
Qed.

Print Assumptions back_path_monotone.
Print Assumptions bottleneck_positive.
Print Assumptions bottleneck_limit.
Print Assumptions bottleneck_signed64.
Print Assumptions minimum_branch.
Print Assumptions scan_minimum_eq.
Print Assumptions native_minimum_is_bottleneck.
Print Assumptions positive_back_nonempty.
Print Assumptions input_bottleneck_bounds.
