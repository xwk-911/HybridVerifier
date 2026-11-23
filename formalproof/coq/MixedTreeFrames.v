From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec Havoc HavocExit LoopAfter TracedLoopExit
  HybridEffects LoopBodyInterface RecursiveLoopPrefixes StructuredEffects StructuredFrames MixedAssertions MixedProgram MixedTree MixedTreeEffects MixedLoopPrefixes.
Import ListNotations.
Set Implicit Arguments.

(* Resource footprints are retained, including nonempty predicate frames.
   Scoping concerns concrete effects; it does not assume execution safety. *)
Theorem mixed_tree_seed_from_footprints pred nl specs impl rho guard body initial count after events s n keep selected p :
  predicates_local pred ->mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->subperm p(wperm initial) ->
  trace_scoped_heap selected pred rho(project_events events)(filter keep(h(freeze s)))(wmem initial)p ->
  seed_realizes pred nl rho n(fst(loop_seed keep selected s n))(snd(loop_seed keep selected s n))after.
Proof.
  intros Local Prefix Model Bound Sub Scope.
  destruct(mixed_tree_prefix_preserves Prefix)as[Frame StoreShape].
  destruct(@trace_scoped_heap_preserved(filter keep(h(freeze s)))selected pred rho initial after(project_events events)p
    Local Frame StoreShape Sub Scope)as[Sub' Shape].
  apply(@loop_seed_sound keep selected pred nl rho s n after p Bound Sub' Shape).
  - unfold env_matches; rewrite(traced_environment Frame); exact(proj1(proj2(proj2 Model))).
  - exact(proj1(proj2(proj2(proj2 Model)))).
Qed.
Theorem mixed_tree_cache_from_footprints pred nl specs impl trace_rho rho guard body initial count after events hs :
  predicates_local pred ->mixed_tree_effect_prefix pred nl specs impl trace_rho guard body initial count after events ->
  (forall r,In r hs ->exists p,subperm p(wperm initial) /\resource_meaning pred rho r(wmem initial)p /\
    forall a,p a ->events_preserve(project_events events)a) ->
  Forall(fun r=>holds_in(resource_meaning pred rho r)after)hs.
Proof.
  intros Local Prefix Cache; apply Forall_forall; intros r Member.
  destruct(Cache r Member)as[p[Sub[R Scope]]]. exists p.
  exact(@unchanged_footprint pred rho r initial after(project_events events)p Local(proj1(mixed_tree_prefix_preserves Prefix))Sub Scope R).
Qed.

(* This discharges the exit_resource_scope used by the while induction step
   from concrete effects and footprint evidence. The remaining analysis task
   is to derive that evidence for the source-selected resources/calls. *)
Theorem mixed_tree_exit_scope_from_footprints pred nl specs impl rho0 rho1 check selected residual invariant guard body initial consumed count after events po :
  predicates_local pred ->mixed_tree_effect_prefix pred nl specs impl rho0 guard body initial count after events ->
  symbolic_models pred rho1(freeze residual)(transfer initial consumed) ->subperm po(wperm initial) ->
  trace_scoped_heap selected pred rho1(project_events events)(h(freeze residual))(wmem initial)po ->
  (forall r,In r(surviving_cache check selected residual) ->exists p,
    subperm p(wperm initial) /\resource_meaning pred rho1 r(wmem initial)p /\forall a,p a ->events_preserve(project_events events)a) ->
  (forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho0 [] after invariant pc ->disjoint pc po) ->
  mixed_exit_resource_scope pred nl rho0 rho1 check selected residual invariant after.
Proof.
  intros Local Prefix Symbolic Sub Scope Cache Separate.
  destruct(mixed_tree_prefix_preserves Prefix)as[Frame StoreShape].
  destruct(@trace_scoped_heap_preserved(h(freeze residual))selected pred rho1 initial after(project_events events)po
    Local Frame StoreShape Sub Scope)as[Sub' Shape].
  assert(models pred nl rho1(havoc_exit_base check selected residual)after)as Base.
  { destruct Symbolic as[_[_[Env Path]]]. split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
    - eapply mixed_tree_cache_from_footprints; [exact Local|exact Prefix|exact Cache].
    - split; [unfold env_matches; rewrite(traced_environment Frame); exact Env|split; [exact Path|constructor]]. }
  intros pc Subc Inv; exists po; split; [exact Base|]. split; [exact Shape|]. split; [exact Sub'|apply Separate; assumption].
Qed.

