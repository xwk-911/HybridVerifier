From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec Havoc HavocExit LoopAfter TracedLoopExit
  HybridEffects LoopBodyInterface RecursiveLoopPrefixes StructuredEffects StructuredFrames MixedAssertions MixedProgram MixedTree MixedTreeEffects MixedLoopPrefixes.
From HybridQCP Require Import TaggedSourceTree PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTreeEffects.
Import ListNotations.
Set Implicit Arguments.

(* Resource footprints are retained, including nonempty predicate frames.
   Scoping concerns concrete effects; it does not assume execution safety. *)
Theorem tagged_tree_seed_from_footprints pred nl specs impl rho guard body initial count after events s n keep selected p :
  predicates_local pred ->tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->subperm p(wperm initial) ->
  trace_scoped_heap selected pred rho(project_events events)(filter keep(h(freeze s)))(wmem initial)p ->
  seed_realizes pred nl rho n(fst(loop_seed keep selected s n))(snd(loop_seed keep selected s n))after.
Proof.
  intros Local Prefix Model Bound Sub Scope.
  destruct(tagged_tree_prefix_preserves Prefix)as[Frame StoreShape].
  destruct(@trace_scoped_heap_preserved(filter keep(h(freeze s)))selected pred rho initial after(project_events events)p
    Local Frame StoreShape Sub Scope)as[Sub' Shape].
  apply(@loop_seed_sound keep selected pred nl rho s n after p Bound Sub' Shape).
  - unfold env_matches; rewrite(traced_environment Frame); exact(proj1(proj2(proj2 Model))).
  - exact(proj1(proj2(proj2(proj2 Model)))).
Qed.
Theorem tagged_tree_cache_from_footprints pred nl specs impl trace_rho rho guard body initial count after events hs :
  predicates_local pred ->tagged_tree_effect_prefix pred nl specs impl trace_rho guard body initial count after events ->
  (forall r,In r hs ->exists p,subperm p(wperm initial) /\resource_meaning pred rho r(wmem initial)p /\
    forall a,p a ->events_preserve(project_events events)a) ->
  Forall(fun r=>holds_in(resource_meaning pred rho r)after)hs.
Proof.
  intros Local Prefix Cache; apply Forall_forall; intros r Member.
  destruct(Cache r Member)as[p[Sub[R Scope]]]. exists p.
  exact(@unchanged_footprint pred rho r initial after(project_events events)p Local(proj1(tagged_tree_prefix_preserves Prefix))Sub Scope R).
Qed.

