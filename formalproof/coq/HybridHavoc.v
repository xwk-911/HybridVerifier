From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume ResourceFilter QuantifiedSupport ProductionBinders
  MemoryFrame ProgramExec StorageShape Havoc HavocShape HavocExit HybridEffects.
Import ListNotations.
Set Implicit Arguments.

Definition traced_resource_scope (selected : resource -> bool) pred rho before events r := match r with
  | Storage c => if selected r then events_preserve_storage events (denote rho(address c)) else
      forall p, resource_meaning pred rho r (wmem before) p -> forall a, p a -> events_preserve events a
  | Predicate _ _ => forall p, resource_meaning pred rho r (wmem before) p -> forall a, p a -> events_preserve events a end.
Definition traced_heap_scope selected pred rho before events hs :=
  forall r, In r hs -> traced_resource_scope selected pred rho before events r.
Lemma traced_unchanged_resource pred rho r before after events p :
  predicates_local pred -> traced_frame events before after -> subperm p (wperm before) ->
  (forall p, resource_meaning pred rho r (wmem before) p -> forall a, p a -> events_preserve events a) ->
  resource_meaning pred rho r (wmem before) p ->
  subperm p (wperm after) /\ resource_meaning pred rho r (wmem after) p.
Proof.
  intros Local Frame Sub Scope Resource.
  assert (forall a, p a -> wperm after a /\ wmem before a=wmem after a) as Preserved.
  { intros a Own; apply (traced_memory Frame); [apply Sub,Own|exact (Scope p Resource a Own)]. }
  split; [intros a Own; exact (proj1(Preserved a Own))|].
  apply (@resource_local pred rho r Local (wmem before)); [intros a Own; exact (proj2(Preserved a Own))|exact Resource].
Qed.
Lemma traced_changed_resource selected pred rho c before after events p :
  traced_storage events before after -> selected(Storage c)=true ->
  events_preserve_storage events (denote rho(address c)) -> subperm p (wperm before) ->
  resource_meaning pred rho (Storage c) (wmem before) p ->
  subperm p (wperm after) /\ havoc_resource_meaning selected pred rho (Storage c) (wmem after) p.
Proof.
  intros Shape Selected Protected Sub Resource.
  pose proof (@resource_implies_storage_shape pred rho c before p Sub Resource) as Before.
  pose proof (Shape _ _ _ Protected Before) as [Owned [Nonzero NewValue]].
  destruct c as [a T [v|]]; cbn in Resource,Owned,Nonzero,NewValue |- *; destruct Resource as [_ [_ Foot]].
  - rewrite Selected; split.
    + intros b H; apply Foot in H; subst b; exact Owned.
    + destruct NewValue as [new New]; exists new; split; [exact Nonzero|]. split; assumption.
  - split.
    + intros b H; apply Foot in H; subst b; exact Owned.
    + split; [exact Nonzero|]. split; assumption.
Qed.
Lemma traced_havoc_resource selected pred rho r before after events p :
  predicates_local pred -> traced_frame events before after -> traced_storage events before after ->
  subperm p (wperm before) -> traced_resource_scope selected pred rho before events r ->
  resource_meaning pred rho r (wmem before) p ->
  subperm p (wperm after) /\ havoc_resource_meaning selected pred rho r (wmem after) p.
Proof.
  intros Local Frame Shape Sub Scope Resource; destruct r as [c|id args].
  - cbn in Scope; destruct (selected(Storage c)) eqn:Sel.
    + eapply traced_changed_resource; eauto.
    + destruct (@traced_unchanged_resource pred rho (Storage c) before after events p Local Frame Sub Scope Resource) as [Own After].
      split; [exact Own|]. destruct c as [a T [v|]]; cbn; [rewrite Sel|]; exact After.
  - eapply traced_unchanged_resource; eauto.
Qed.
Theorem traced_havoc_heap hs : forall selected pred rho before after events p,
  predicates_local pred -> traced_frame events before after -> traced_storage events before after ->
  subperm p (wperm before) -> traced_heap_scope selected pred rho before events hs ->
  heap_meaning pred rho hs (wmem before) p ->
  subperm p (wperm after) /\ havoc_heap_meaning selected pred rho hs (wmem after) p.
Proof.
  induction hs as [|r hs IH]; intros selected pred rho before after events p Local Frame Shape Sub Scope Heap.
  - split; [intros a Own; exfalso; exact(Heap a Own)|exact Heap].
  - destruct Heap as [pr [ph [D [Join [R H]]]]].
    assert (subperm pr (wperm before)) as Sr by (intros a Own; apply Sub,Join; auto).
    assert (subperm ph (wperm before)) as Sh by (intros a Own; apply Sub,Join; auto).
    destruct (@traced_havoc_resource selected pred rho r before after events pr Local Frame Shape Sr
      (Scope r (or_introl eq_refl)) R) as [Pr Rafter].
    destruct (IH selected pred rho before after events ph Local Frame Shape Sh
      ltac:(intros r' Member; apply Scope; right; exact Member) H) as [Ph Hafter].
    split; [intros a Own; apply Join in Own; destruct Own; auto|].
    exists pr,ph; split; [exact D|]. split; [exact Join|]. split; assumption.
Qed.

Theorem traced_loop_body_seed pred nl rho before after events s n keep selected :
  predicates_local pred -> traced_frame events before after -> traced_storage events before after ->
  models pred nl rho s before -> bounded_state n s ->
  traced_heap_scope selected pred rho before events (filter keep(h(freeze s))) ->
  exists rho', agrees_below n rho rho' /\ n<=snd(loop_seed keep selected s n) /\
    models pred nl rho' (fst(loop_seed keep selected s n)) after /\
    heap_wf(freeze(fst(loop_seed keep selected s n))) /\
    bounded_state (snd(loop_seed keep selected s n)) (fst(loop_seed keep selected s n)).
Proof.
  intros Local Frame Shape [[p [Sub Heap]] [Opt [Env [Path NL]]]] Bound Scope.
  destruct (@filter_heap_subperm pred rho keep (h(freeze s)) (wmem before) p Heap) as [q [Sq Hq]].
  assert (subperm q (wperm before)) as Subq by (intros a H; apply Sub,Sq,H).
  destruct (@traced_havoc_heap (filter keep(h(freeze s))) selected pred rho before after events q
    Local Frame Shape Subq Scope Hq) as [Subafter Heapafter].
  apply (@loop_seed_sound keep selected pred nl rho s n after q Bound Subafter Heapafter).
  - unfold env_matches; rewrite (traced_environment Frame); exact Env.
  - exact Path.
Qed.
Theorem traced_loop_exit_seed pred nl rho before after events consumed s n check selected :
  predicates_local pred -> ReadCPS.symcheck_sound check -> traced_frame events before after -> traced_storage events before after ->
  symbolic_models pred rho (freeze s) (transfer before consumed) -> heap_wf(freeze s) -> bounded_state n s ->
  traced_heap_scope selected pred rho before events (h(freeze s)) ->
  (forall a, subtract_perm (wperm before) consumed a ->
    (forall t, In t (havoc_addresses selected(h(freeze s))) -> a<>denote rho t) -> events_preserve events a) ->
  exists rho', agrees_below n rho rho' /\ n<=snd(loop_exit_seed check selected s n) /\
    models pred nl rho' (fst(loop_exit_seed check selected s n)) after /\
    heap_wf(freeze(fst(loop_exit_seed check selected s n))) /\
    bounded_state (snd(loop_exit_seed check selected s n)) (fst(loop_exit_seed check selected s n)).
Proof.
  intros Local Sound Frame Shape Symbolic Wf Bound Scope Covered.
  pose proof Symbolic as [[p [Sub Heap]] Rest].
  assert (subperm p (wperm before)) as Subp by (intros a H; exact (proj1(Sub a H))).
  destruct (@traced_havoc_heap (h(freeze s)) selected pred rho before after events p
    Local Frame Shape Subp Scope Heap) as [Subafter Heapafter].
  apply (@loop_exit_seed_sound pred nl rho check selected s n (transfer before consumed) after p
    Sound Symbolic Wf Bound); [|exact Heapafter|exact Subafter].
  constructor; [exact (traced_environment Frame)|]. intros a Residual Away.
  apply (traced_memory Frame); [exact (proj1 Residual)|apply Covered; assumption].
Qed.
