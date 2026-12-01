Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import helper_lib array_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma mate_member pairs r:0<=Mate pairs r->In(Mate pairs r,r)pairs.
Proof.
  induction pairs as[|[x s]tail IH];cbn[Mate];intro H;[lia|].
  destruct(Z.eqb s r)eqn:Heq;[apply Z.eqb_eq in Heq;subst s;left;reflexivity|right;apply IH;exact H].
Qed.
Lemma mate_hit pairs x r:NoDup(map snd pairs)->In(x,r)pairs->Mate pairs r=x.
Proof.
  induction pairs as[|[y s]tail IH];cbn[map In Mate];intros Hnd Hin;[contradiction|].
  inversion Hnd as[|? ? Hnot Htail];subst.
  destruct Hin as[Heq|Hin].
  - inversion Heq;subst;rewrite Z.eqb_refl;reflexivity.
  - assert(Hsr:s<>r).
    { intro Heq;subst s;apply Hnot;apply in_map_iff;exists(x,r);simpl;auto. }
    apply Z.eqb_neq in Hsr;rewrite Hsr;apply IH;assumption.
Qed.
Lemma mate_nonnegative_iff pairs x r:0<=x->NoDup(map snd pairs)->
  (Mate pairs r=x<->In(x,r)pairs).
Proof.
  intros Hx Hnd;split;[intro Heq;rewrite <-Heq;apply mate_member;lia|apply mate_hit;exact Hnd].
Qed.
Lemma mate_remove_away pairs removed r:r<>removed->Mate(RemoveRight removed pairs)r=Mate pairs r.
Proof.
  intro Hne;induction pairs as[|[x s]tail IH];cbn[RemoveRight filter Mate snd];[reflexivity|].
  unfold RemoveRight in IH;destruct(Z.eqb s removed)eqn:Hs;cbn[negb filter Mate].
  - apply Z.eqb_eq in Hs;subst s.
    assert(Hr:Z.eqb removed r=false)by(apply Z.eqb_neq;lia);rewrite Hr;exact IH.
  - cbn[Mate];destruct(Z.eqb s r);[reflexivity|exact IH].
Qed.
Lemma rarray_store right values pairs r x:RArray right values pairs->Vertex right r->
  RArray right(replace_Znth r x values)((x,r)::RemoveRight r pairs).
Proof.
  intros[Hlen Hlookup]Hr;split;[rewrite replace_length;exact Hlen|].
  intros s Hs;cbn[Mate];destruct(Z.eq_dec s r)as[->|Hne].
  - rewrite Z.eqb_refl;rewrite Znth_replace_Znth_Same by(unfold Vertex in *;lia);reflexivity.
  - assert(Hrs:Z.eqb r s=false)by(apply Z.eqb_neq;lia);rewrite Hrs.
    rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia).
    rewrite mate_remove_away by exact Hne;apply Hlookup;exact Hs.
Qed.
Lemma reverse_flip_right_unique old path:NoDup(map snd old)->NoDup(map snd(ReverseFlip old path)).
Proof.
  intro Hnd;induction path as[|[x r]tail IH];[exact Hnd|].
  change(NoDup(r::map snd(RemoveRight r(ReverseFlip old tail))));constructor.
  - apply remove_right_fresh.
  - apply nodup_project_filter;exact IH.
Qed.
Lemma reverse_flip_members old path x r:NoDup(map snd path)->
  (In(x,r)(ReverseFlip old path)<->In(x,r)path\/(In(x,r)old/\~In r(map snd path))).
Proof.
  induction path as[|[y s]tail IH];intro Hnd;[simpl;tauto|].
  inversion Hnd as[|? ? Hnot Htail];subst.
  change((y,s)=(x,r)\/In(x,r)(RemoveRight s(ReverseFlip old tail))<->
    ((y,s)=(x,r)\/In(x,r)tail)\/(In(x,r)old/\~In r(s::map snd tail))).
  rewrite remove_right_member,IH by exact Htail.
  assert(Hfresh:In(x,r)tail->r<>s).
  { intros Hin Heq;subst r;apply Hnot;apply in_map_iff;exists(x,s);simpl;auto. }
  simpl;intuition congruence.
Qed.
Lemma last_snoc_projections prefix x r:
  LastLeft(prefix++[(x,r)])=x/\LastRight(prefix++[(x,r)])=r/\
  DropLast(prefix++[(x,r)])=prefix.
Proof.
  unfold LastLeft,LastRight,DropLast;rewrite last_last;split;[reflexivity|split;[reflexivity|]].
  rewrite length_app;cbn[length];replace(Nat.pred(length prefix+1))with(length prefix)by lia.
  rewrite firstn_app,firstn_all,Nat.sub_diag;cbn[firstn];rewrite app_nil_r;reflexivity.
Qed.
Lemma projected_pair_fresh {A}(project:A->Z)before e after:
  NoDup(map project(before++e::after))->~In(project e)(map project after).
Proof.
  revert e after;induction before as[|a before IH];intros e after H;cbn[app map]in H.
  - inversion H;assumption.
  - inversion H;subst;apply IH;assumption.
Qed.
Lemma projected_suffix_nodup {A}(project:A->Z)before after:
  NoDup(map project(before++after))->NoDup(map project after).
Proof. induction before;cbn[app map];intro H;[exact H|inversion H;subst;apply IHbefore;assumption]. Qed.
Lemma projected_prefix_fresh {A}(project:A->Z)before after e:
  NoDup(map project(before++after))->In e before->~In(project e)(map project after).
Proof.
  revert after e;induction before as[|a before IH];intros after e Hnd Hin;[contradiction|].
  cbn[app map]in Hnd;inversion Hnd as[|? ? Hnot Htail];subst.
  destruct Hin as[Heq|Hin];[subst e|apply IH with(after:=after);assumption].
  intro H;apply Hnot;rewrite map_app;apply in_or_app;right;exact H.
Qed.
Lemma matching_last_valid edges prefix right before x r after:
  Matching edges prefix right(before++(x,r)::after)->Vertex prefix x/\Vertex right r.
Proof.
  intro H;pose proof(matching_member _ _ _ _ _ _ H ltac:(apply in_or_app;right;left;reflexivity))as[_ Hbounds];exact Hbounds.
Qed.
Lemma alternating_previous old root before x r after:before<>[]->
  Alternating old root(before++(x,r)::after)->In(x,LastRight before)old.
Proof.
  revert root;induction before as[|[a b]tail IH];intros root Hne H;[contradiction|].
  destruct tail as[|[y s]rest].
  - cbn[app Alternating]in H;exact(proj1(proj2 H)).
  - cbn[app Alternating]in H.
    apply(IH y ltac:(discriminate)(proj2(proj2 H))).
Qed.
Lemma pending_unique edges root right old before x r done values:
  Matching edges root right old->Matching edges(root+1)right(before++(x,r)::done)->
  Alternating old root(before++(x,r)::done)->RArray right values(ReverseFlip old done)->
  UniqueLeft right values x(LastRight before).
Proof.
  intros Hold Hpath Halt[Hlen Hlookup].
  pose proof(matching_last_valid _ _ _ _ _ _ _ Hpath)as[Hx Hr].
  assert(Hx0:0<=x)by(unfold Vertex in Hx;lia).
  assert(Hfresh:~In x(map fst done)).
  { apply(projected_pair_fresh fst before(x,r)done);exact(matching_left_unique _ _ _ _ Hpath). }
  assert(Hnddone:NoDup(map snd done)).
  { apply(projected_suffix_nodup snd(before++[(x,r)])done).
    rewrite <-app_assoc;exact(matching_right_unique _ _ _ _ Hpath). }
  assert(Hrightunique:NoDup(map snd(ReverseFlip old done))).
  { apply reverse_flip_right_unique;exact(matching_right_unique _ _ _ _ Hold). }
  assert(Hcurrent:forall s,Vertex right s->
    (Znth s values 0=x<->In(x,s)old/\~In s(map snd done))).
  { intros s Hs;rewrite Hlookup by exact Hs.
    rewrite mate_nonnegative_iff by assumption.
    rewrite reverse_flip_members by exact Hnddone.
    assert(Hnot:~In(x,s)done)by(intro Hin;apply Hfresh;apply in_map_iff;exists(x,s);simpl;auto).
    tauto. }
  destruct before as[|e tail].
  - assert(Hroot:x=root)by(exact(proj1 Halt));subst x.
    change(UniqueLeft right values root(-1));unfold UniqueLeft.
    split;[lia|split;[right;reflexivity|]].
    intros s Hs;rewrite Hcurrent by exact Hs;split.
    + intros[Hin _];pose proof(matching_member _ _ _ _ _ _ Hold Hin)as[_[Hbad _]].
      unfold Vertex in Hbad;lia.
    + intro Heq;unfold Vertex in Hs;lia.
  - assert(Holdedge:In(x,LastRight(e::tail))old).
    { apply(alternating_previous old root(e::tail)x r done);[discriminate|exact Halt]. }
    pose proof(matching_member _ _ _ _ _ _ Hold Holdedge)as[_[_ Htarget]].
    assert(Htargetfresh:~In(LastRight(e::tail))(map snd done)).
    { assert(Hbefore:(e::tail)<>[])by discriminate.
      apply exists_last in Hbefore;destruct Hbefore as[prefix[last_edge Heq]].
      destruct last_edge as[y s].
      assert(Hin:In(y,s)(e::tail))by(rewrite Heq;apply in_or_app;right;left;reflexivity).
      assert(Hlast:LastRight(e::tail)=s)by(rewrite Heq;apply(proj1(proj2(last_snoc_projections prefix y s)))).
      rewrite Hlast;apply(projected_prefix_fresh snd((e::tail)++[(x,r)])done(y,s)).
      - rewrite <-app_assoc;exact(matching_right_unique _ _ _ _ Hpath).
      - apply in_or_app;left;exact Hin. }
    unfold UniqueLeft;split;[unfold Vertex in Htarget;lia|split;[left;exact(proj2 Htarget)|]].
    intros s Hs;rewrite Hcurrent by exact Hs;split.
    + intros[Hin Hnot].
      pose proof(projection_injective fst old(x,s)(x,LastRight(e::tail))
        (matching_left_unique _ _ _ _ Hold)Hin Holdedge eq_refl)as Heq.
      injection Heq;auto.
    + intro Heq;subst s;auto.
Qed.
Lemma matching_last_right edges prefix right path:
  Matching edges prefix right path->path<>[]->Vertex right(LastRight path).
Proof.
  intros Hm Hne;apply exists_last in Hne;destruct Hne as[before[[x r]Heq]].
  rewrite Heq in Hm|-*.
  pose proof(matching_last_valid edges prefix right before x r [] Hm)as[_ Hr].
  unfold LastRight;rewrite last_last;exact Hr.
Qed.
Lemma augment_self edges root right old path pending done parents values cursor:
  AugmentState edges root right old path pending done parents values cursor->
  SuccessPath edges root right old parents(LastRight path)path/\Vertex right(LastRight path).
Proof.
  intros[Hsuccess Hrest];split;[exact Hsuccess|].
  pose proof Hsuccess as[Hm[Halt Hother]].
  apply(matching_last_right _ _ _ _ Hm);intro Heq;subst path;contradiction.
Qed.
Lemma augment_read edges root right old path pending done parents values cursor:
  Matching edges root right old->
  AugmentState edges root right old path pending done parents values cursor->0<=cursor->
  0<=Znth cursor parents(-1)<=root/\
  Znth cursor parents(-1)=LastLeft pending/\
  UniqueLeft right values(Znth cursor parents(-1))(BeforeRight pending).
Proof.
  intros Hold[Hsuccess[Hsplit[Harray Hcursor]]]Hnonnegative.
  assert(Hne:pending<>[])by(intro Heq;subst pending;cbn[LastRight last snd]in Hcursor;lia).
  apply exists_last in Hne;destruct Hne as[before[[x r]Hpending]].
  rewrite Hpending in Hsplit,Hcursor|-*.
  destruct(last_snoc_projections before x r)as[Hleft[Hright Hdrop]].
  assert(Hcr:cursor=r)by(etransitivity;[exact Hcursor|exact Hright]);clear Hcursor;subst cursor.
  pose proof Hsuccess as[Hmatching[Halt[Hparents Hlast]]].
  rewrite Hsplit,<-app_assoc in Hmatching,Halt,Hparents.
  pose proof(matching_last_valid _ _ _ _ _ _ _ Hmatching)as[Hx Hr].
  pose proof(pending_unique _ _ _ _ _ _ _ _ _ Hold Hmatching Halt Harray)as Hunique.
  assert(Hparent:Znth r parents(-1)=x).
  { exact((proj1(Forall_forall _ _)Hparents)(x,r)ltac:(apply in_or_app;right;left;reflexivity)). }
  rewrite Hparent;unfold LastLeft,BeforeRight;rewrite last_last;cbn[fst].
  split;[unfold Vertex in Hx;lia|split;[reflexivity|]].
  exact(eq_ind_r(fun prefix=>UniqueLeft right values x(LastRight prefix))Hunique Hdrop).
Qed.
Lemma augment_store edges root right old path pending done parents values cursor:
  AugmentState edges root right old path pending done parents values cursor->0<=cursor->
  AugmentState edges root right old path(DropLast pending)(PushDone pending done)parents
    (replace_Znth cursor(LastLeft pending)values)(BeforeRight pending).
Proof.
  intros[Hsuccess[Hsplit[Harray Hcursor]]]Hnonnegative.
  assert(Hne:pending<>[])by(intro Heq;subst pending;cbn[LastRight last snd]in Hcursor;lia).
  apply exists_last in Hne;destruct Hne as[before[[x r]Hpending]].
  rewrite Hpending in Hsplit,Hcursor|-*.
  destruct(last_snoc_projections before x r)as[Hleft[Hright Hdrop]].
  assert(Hcr:cursor=r)by(etransitivity;[exact Hcursor|exact Hright]);clear Hcursor;subst cursor.
  pose proof Hsuccess as[Hmatching Hother];rewrite Hsplit,<-app_assoc in Hmatching.
  pose proof(matching_last_valid _ _ _ _ _ _ _ Hmatching)as[Hx Hr].
  pose proof(rarray_store _ _ _ _ x Harray Hr)as Hupdated.
  unfold PushDone,BeforeRight,LastLeft;rewrite last_last;cbn[fst].
  assert(Hstep:AugmentState edges root right old path before((x,r)::done)parents
    (replace_Znth r x values)(LastRight before)).
  { unfold AugmentState;split;[exact Hsuccess|split;[rewrite <-app_assoc in Hsplit;exact Hsplit|]].
    split;[exact Hupdated|reflexivity]. }
  exact(eq_ind_r(fun prefix=>AugmentState edges root right old path prefix((x,r)::done)parents
    (replace_Znth r x values)(LastRight prefix))Hstep Hdrop).
Qed.
Lemma reverse_flip_size edges root right old path:
  Maximum edges root right old->Matching edges(root+1)right path->Alternating old root path->
  length(ReverseFlip old path)=S(length old).
Proof.
  intros Hmax Hpath Halt.
  assert(Hold:Matching edges(root+1)right old).
  { eapply matching_prefix_mono with(p:=root);[lia|exact(proj1 Hmax)]. }
  pose proof(flip_chain_correct _ _ _ _ _ _ Hold Hpath(root_unmatched _ _ _ _ (proj1 Hmax))Halt)as[_ Hsize].
  rewrite reverse_flip_equals_forward by exact(matching_right_unique _ _ _ _ Hpath);exact Hsize.
Qed.
Lemma augment_finished left right us vs root result matrix base old path pending done parents values cursor:
  OldState left right us vs root result matrix base old->
  AugmentState(GraphEdges us vs)root right old path pending done parents values cursor->cursor<0->
  OuterState left right us vs(root+1)(result+1)matrix values.
Proof.
  intros[Hmatrix[Hmax[Hbase Hcount]]][Hsuccess[Hsplit[Harray Hcursor]]]Hnegative.
  pose proof Hsuccess as[Hmatching[Halt Hother]].
  assert(Hnil:pending=[]).
  { destruct pending as[|e tail];[reflexivity|].
    assert(Hne:e::tail<>[])by discriminate.
    apply exists_last in Hne;destruct Hne as[before[[x r]Heq]].
    rewrite Heq in Hsplit,Hcursor.
    assert(Hcr:cursor=r)by(etransitivity;[exact Hcursor|exact(proj1(proj2(last_snoc_projections before x r)))]).
    rewrite Hsplit,<-app_assoc in Hmatching.
    pose proof(matching_last_valid _ _ _ _ _ _ _ Hmatching)as[_ Hr].
    unfold Vertex in Hr;lia. }
  subst pending;cbn[app]in Hsplit;subst done.
  pose proof(reverse_flip_maximum _ _ _ _ _ Hmax Hmatching Halt)as Hnew.
  pose proof(reverse_flip_size _ _ _ _ _ Hmax Hmatching Halt)as Hsize.
  unfold OuterState;split;[exact Hmatrix|exists(ReverseFlip old path);split;[exact Hnew|split;[exact Harray|]]].
  rewrite Hcount,Hsize,Nat2Z.inj_succ;lia.
Qed.

Print Assumptions mate_member.
Print Assumptions mate_hit.
Print Assumptions mate_nonnegative_iff.
Print Assumptions mate_remove_away.
Print Assumptions rarray_store.
Print Assumptions reverse_flip_right_unique.
Print Assumptions reverse_flip_members.
Print Assumptions last_snoc_projections.
Print Assumptions projected_pair_fresh.
Print Assumptions projected_suffix_nodup.
Print Assumptions projected_prefix_fresh.
Print Assumptions matching_last_valid.
Print Assumptions alternating_previous.
Print Assumptions pending_unique.
Print Assumptions matching_last_right.
Print Assumptions augment_self.
Print Assumptions augment_read.
Print Assumptions augment_store.
Print Assumptions reverse_flip_size.
Print Assumptions augment_finished.
