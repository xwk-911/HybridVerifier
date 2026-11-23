From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ResourceFilter QuantifiedSupport ProductionBinders MemoryFrame ProgramExec StorageShape Havoc HavocExit HybridEffects HybridHavoc
  TracedLoopExit LoopAfter HybridContracts DeclarationCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects.
Import ListNotations.
Set Implicit Arguments.

(* Annotate the SAME chosen separating decomposition as ordinary H. A
   predicate may have multiple possible footprints; only the actual chosen
   one must be protected. H? is handled independently below. *)
Definition resource_event_scope (selected:resource->bool) rho events r (p:permission) := match r with
  | Storage c=>if selected r then events_preserve_storage events(denote rho(address c))
      else forall a,p a ->events_preserve events a
  | Predicate _ _=>forall a,p a ->events_preserve events a end.
Fixpoint trace_scoped_heap selected pred rho events hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\resource_event_scope selected rho events r p)
      (trace_scoped_heap selected pred rho events rest)end.
Lemma trace_scoped_heap_erases hs : forall selected pred rho events m p,
  trace_scoped_heap selected pred rho events hs m p ->heap_meaning pred rho hs m p.
Proof.
  induction hs as[|r hs IH]; intros selected pred rho events m p Heap; [exact Heap|].
  destruct Heap as[pr[ph[D[J[[R Scope]H]]]]]; exists pr,ph; split; [exact D|]. split; [exact J|]. split; [exact R|].
  eapply IH; exact H.
Qed.
Lemma unchanged_footprint pred rho r before after events p :
  predicates_local pred ->traced_frame events before after ->subperm p(wperm before) ->
  (forall a,p a ->events_preserve events a) ->resource_meaning pred rho r(wmem before)p ->
  subperm p(wperm after) /\resource_meaning pred rho r(wmem after)p.
Proof.
  intros Local Frame Sub Scope Resource.
  assert(forall a,p a ->wperm after a /\wmem before a=wmem after a)as Preserved.
  { intros a Own; apply(traced_memory Frame); [apply Sub,Own|apply Scope,Own]. }
  split; [intros a Own; exact(proj1(Preserved a Own))|].
  eapply resource_local; [exact Local|intros a Own; exact(proj2(Preserved a Own))|exact Resource].
Qed.
Theorem trace_scoped_heap_preserved hs : forall selected pred rho before after events p,
  predicates_local pred ->traced_frame events before after ->traced_storage events before after ->
  subperm p(wperm before) ->trace_scoped_heap selected pred rho events hs(wmem before)p ->
  subperm p(wperm after) /\havoc_heap_meaning selected pred rho hs(wmem after)p.
Proof.
  induction hs as[|r hs IH]; intros selected pred rho before after events p Local Frame StoreShape Sub Heap.
  - split; [intros a Own; exfalso; exact(Heap a Own)|exact Heap].
  - destruct Heap as[pr[ph[D[J[[R Scope]H]]]]].
    assert(subperm pr(wperm before))as Sr by(intros a Own; apply Sub,J; auto).
    assert(subperm ph(wperm before))as Sh by(intros a Own; apply Sub,J; auto).
    assert(subperm pr(wperm after) /\havoc_resource_meaning selected pred rho r(wmem after)pr)as Ra.
    { destruct r as[c|id args].
      - cbn in Scope; destruct(selected(Storage c))eqn:Selected.
        + eapply traced_changed_resource; eassumption.
        + destruct(@unchanged_footprint pred rho(Storage c)before after events pr Local Frame Sr Scope R)as[Sub' R'].
          split; [exact Sub'|]. destruct c as[a T[v|]]; cbn; [rewrite Selected|]; exact R'.
      - exact(@unchanged_footprint pred rho(Predicate id args)before after events pr Local Frame Sr Scope R). }
    destruct Ra as[Pr Rafter].
    destruct(IH selected pred rho before after events ph Local Frame StoreShape Sh H)as[Ph Hafter].
    split; [intros a Own; apply J in Own; destruct Own; auto|].
    exists pr,ph; split; [exact D|]. split; [exact J|]. split; assumption.
Qed.
Theorem structured_seed_from_footprints pred nl specs impl rho guard body initial count after events s n keep selected p :
  predicates_local pred ->structured_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->subperm p(wperm initial) ->
  trace_scoped_heap selected pred rho(project_events events)(filter keep(h(freeze s)))(wmem initial)p ->
  seed_realizes pred nl rho n(fst(loop_seed keep selected s n))(snd(loop_seed keep selected s n))after.
Proof.
  intros Local Prefix Model Bound Sub Scope.
  destruct(structured_prefix_preserves Prefix)as[Frame StoreShape].
  destruct(@trace_scoped_heap_preserved(filter keep(h(freeze s)))selected pred rho initial after(project_events events)p
    Local Frame StoreShape Sub Scope)as[Sub' Shape].
  apply(@loop_seed_sound keep selected pred nl rho s n after p Bound Sub' Shape).
  - unfold env_matches; rewrite(traced_environment Frame); exact(proj1(proj2(proj2 Model))).
  - exact(proj1(proj2(proj2(proj2 Model)))).
Qed.
Theorem structured_cache_from_footprints pred nl specs impl trace_rho rho guard body initial count after events hs :
  predicates_local pred ->structured_effect_prefix pred nl specs impl trace_rho guard body initial count after events ->
  (forall r,In r hs ->exists p,subperm p(wperm initial) /\resource_meaning pred rho r(wmem initial)p /\
    forall a,p a ->events_preserve(project_events events)a) ->
  Forall(fun r=>holds_in(resource_meaning pred rho r)after)hs.
Proof.
  intros Local Prefix Cache; apply Forall_forall; intros r Member.
  destruct(Cache r Member)as[p[Sub[R Scope]]]. exists p.
  exact(@unchanged_footprint pred rho r initial after(project_events events)p Local(proj1(structured_prefix_preserves Prefix))Sub Scope R).
Qed.

(* This discharges the exit_resource_scope used by the while induction step
   from concrete effects and footprint evidence. The remaining analysis task
   is to derive that evidence for the source-selected resources/calls. *)
Theorem structured_exit_scope_from_footprints pred nl specs impl rho0 rho1 check selected residual invariant guard body initial consumed count after events po :
  predicates_local pred ->structured_effect_prefix pred nl specs impl rho0 guard body initial count after events ->
  symbolic_models pred rho1(freeze residual)(transfer initial consumed) ->subperm po(wperm initial) ->
  trace_scoped_heap selected pred rho1(project_events events)(h(freeze residual))(wmem initial)po ->
  (forall r,In r(surviving_cache check selected residual) ->exists p,
    subperm p(wperm initial) /\resource_meaning pred rho1 r(wmem initial)p /\forall a,p a ->events_preserve(project_events events)a) ->
  (forall pc,subperm pc(wperm after) ->hybrid_meaning pred nl rho0 after invariant pc ->disjoint pc po) ->
  exit_resource_scope pred nl rho0 rho1 check selected residual invariant after.
Proof.
  intros Local Prefix Symbolic Sub Scope Cache Separate.
  destruct(structured_prefix_preserves Prefix)as[Frame StoreShape].
  destruct(@trace_scoped_heap_preserved(h(freeze residual))selected pred rho1 initial after(project_events events)po
    Local Frame StoreShape Sub Scope)as[Sub' Shape].
  assert(models pred nl rho1(havoc_exit_base check selected residual)after)as Base.
  { destruct Symbolic as[_[_[Env Path]]]. split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
    - eapply structured_cache_from_footprints; [exact Local|exact Prefix|exact Cache].
    - split; [unfold env_matches; rewrite(traced_environment Frame); exact Env|split; [exact Path|constructor]]. }
  intros pc Subc Inv; exists po; split; [exact Base|]. split; [exact Shape|]. split; [exact Sub'|apply Separate; assumption].
Qed.

(* Value changes are permitted on havoc-selected cells, but allocation/type
   and initialization must survive. Release events therefore cannot be
   ignored merely because the old symbolic value will be replaced by fresh. *)
Lemma released_slot_is_not_shape_protected events a : In(Released a)events ->
  ~events_preserve_storage(project_events events)a.
Proof.
  intros Member Protected.
  assert(In(release_marker a)(project_events events))as InTrace.
  { apply in_flat_map; exists(Released a); split; [exact Member|left; reflexivity]. }
  apply Forall_forall with(x:=release_marker a)in Protected; [exact(Protected eq_refl)|exact InTrace].
Qed.
