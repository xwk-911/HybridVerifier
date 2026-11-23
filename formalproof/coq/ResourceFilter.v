From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

Fixpoint select_resource (matches : resource -> bool) hs : option (resource * list resource) :=
  match hs with
  | [] => None
  | r::rest => if matches r then Some (r,rest)
    else match select_resource matches rest with
      Some (hit,rest') => Some (hit,r::rest') | None => None end
  end.
Lemma select_resource_matches matches hs hit rest :
  select_resource matches hs = Some (hit,rest) -> matches hit = true.
Proof.
  revert rest; induction hs as [|r hs IH]; intros rest E; [discriminate|].
  cbn in E; destruct (matches r) eqn:M.
  - inversion E; subst; exact M.
  - destruct (select_resource matches hs) as [[r' rest']|] eqn:S; [|discriminate].
    inversion E; subst; eapply IH; reflexivity.
Qed.
Theorem select_resource_frame pred rho matches hs hit rest m p :
  heap_meaning pred rho hs m p -> select_resource matches hs = Some (hit,rest) ->
  exists pc pr, resource_meaning pred rho hit m pc /\ heap_meaning pred rho rest m pr /\
    disjoint pc pr /\ joins pc pr p.
Proof.
  revert rest p; induction hs as [|r hs IH]; intros rest p Heap E; [discriminate|].
  destruct Heap as [pa [pt [D [J [HR HT]]]]].
  cbn in E; destruct (matches r).
  - inversion E; subst; exists pa,pt; auto.
  - destruct (select_resource matches hs) as [[r' rest']|] eqn:S; [|discriminate].
    inversion E; subst.
    destruct (IH rest' pt HT eq_refl) as [pc [pr [Hit [Rest [Dr Jr]]]]].
    destruct (@frame_reassociate (resource_meaning pred rho r) (resource_meaning pred rho hit)
      (heap_meaning pred rho rest') m p pa pt pc pr D J HR Dr Jr Hit Rest) as [D' [J' H]].
    exists pc,(union_perm pa pr); auto.
Qed.
Lemma filter_selected matches keep hs hit rest :
  select_resource matches hs = Some (hit,rest) -> keep hit = false ->
  filter keep hs = filter keep rest.
Proof.
  revert rest; induction hs as [|r hs IH]; intros rest E K; [discriminate|].
  cbn in E; destruct (matches r).
  - inversion E; subst; cbn; rewrite K; reflexivity.
  - destruct (select_resource matches hs) as [[r' rest']|] eqn:S; [|discriminate].
    inversion E; subst; cbn; rewrite (IH rest' eq_refl K); reflexivity.
Qed.
Lemma filter_heap_subperm pred rho keep hs m p :
  heap_meaning pred rho hs m p -> exists q,
    subperm q p /\ heap_meaning pred rho (filter keep hs) m q.
Proof.
  revert p; induction hs as [|r hs IH]; intros p H.
  - exists p; split; [intros a Ha; exact Ha|exact H].
  - destruct H as [pa [pr [D [J [R Rest]]]]].
    destruct (IH pr Rest) as [q [Sub Heap]].
    cbn; destruct (keep r).
    + exists (union_perm pa q); split.
      * intros a [Ha|Hq]; apply J; auto.
      * exists pa,q; split.
        -- intros a Ha Hq; apply (D a Ha),Sub; exact Hq.
        -- split; [intro a; reflexivity|auto].
    + exists q; split; [|exact Heap]. intros a Hq; apply J; right; auto.
Qed.
Lemma filter_heap_away pred rho keep hs m p a :
  heap_meaning pred rho hs m p ->
  (forall r q, In r hs -> resource_meaning pred rho r m q -> keep r = true -> ~q a) ->
  exists q, subperm q p /\ ~q a /\ heap_meaning pred rho (filter keep hs) m q.
Proof.
  revert p; induction hs as [|r hs IH]; intros p H Away.
  - exists p; split; [intros x Hx; exact Hx|]. split; [exact (H a)|exact H].
  - destruct H as [pa [pr [D [J [R Rest]]]]].
    destruct (IH pr Rest) as [q [Sub [No Heap]]].
    { intros r' q' Hin; exact (Away r' q' (or_intror Hin)). }
    cbn; destruct (keep r) eqn:K.
    + exists (union_perm pa q); split.
      * intros x [Ha|Hq]; apply J; auto.
      * split.
        -- intros [Ha|Hq]; [exact (Away r pa (or_introl eq_refl) R K Ha)|exact (No Hq)].
        -- exists pa,q; split.
           ++ intros x Ha Hq; apply (D x Ha),Sub; exact Hq.
           ++ split; [intro x; reflexivity|auto].
    + exists q; split; [|auto]. intros x Hq; apply J; right; auto.
Qed.

Lemma select_resource_member matches hs hit rest :
  select_resource matches hs = Some (hit,rest) -> In hit hs.
Proof.
  revert rest; induction hs as [|r hs IH]; intros rest E; [discriminate|].
  cbn in E; destruct (matches r).
  - inversion E; subst; left; reflexivity.
  - destruct (select_resource matches hs) as [[r' rest']|] eqn:S; [|discriminate].
    inversion E; subst; right; eapply IH; reflexivity.
Qed.
