From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec HybridContracts HybridTemplateCall HybridProgram
  Havoc HavocExit LoopAfter TracedLoopExit HybridEffects DeclarationCPS
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  FootprintFrames StructuredAnalysis StructuredFootprints MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedLoopPrefixes MixedTreeAnalysis MixedTreeFootprints.
Import ListNotations.
Set Implicit Arguments.

(* Entry consumption can extend the symbolic valuation. Reinterpret the
   same concrete iterations under that extension before applying the source
   analysis to the residual heap. No heap or NL assertion is silently moved
   from the entry world to the exit world. *)
Theorem mixed_tree_exit_from_syntax pred nl specs impl rho0 rho1 check selected residual inv guard body initial consumed count after loc po :
  predicates_local pred ->
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  agree_on(mixed_tree_vars specs(MWhile loc inv guard body))rho0 rho1 ->
  mixed_tree_calls_ready pred nl specs impl rho0 initial(MWhile loc inv guard body) ->
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho0 guard initial count after ->
  symbolic_models pred rho1(freeze residual)(transfer initial consumed) ->subperm po(wperm initial) ->
  mixed_tree_scoped_heap selected pred nl specs rho1(wenv initial)body(h(freeze residual))(wmem initial)po ->
  (forall r,In r(surviving_cache check selected residual) ->exists p,subperm p(wperm initial) /\
    resource_meaning pred rho1 r(wmem initial)p /\
    mixed_tree_footprint_protected pred nl specs rho1(wenv initial)body p /\
    footprint_unwritten(wenv initial)(mixed_tree_write_hints body)p) ->
  (forall pc,subperm pc(wperm after) ->mixed_meaning pred nl rho0 [] after inv pc ->disjoint pc po) ->
  mixed_exit_resource_scope pred nl rho0 rho1 check selected residual inv after.
Proof.
  intros Local Contracts Agree Ready Prefix Residual Sub Scope Cache Separate.
  assert(mixed_tree_calls_ready pred nl specs impl rho1 initial(MWhile loc inv guard body))as Ready1.
  { eapply mixed_tree_calls_ready_agree; eassumption. }
  assert(body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho1 guard initial count after)as Prefix1.
  { eapply body_prefix_agree; [|intros z H; apply Agree; cbn; repeat rewrite in_app_iff; auto|exact Prefix].
    intros before out Run; eapply(@mixed_tree_runs_agree specs impl rho0 rho1); [exact Run|].
    intros z H; apply Agree; cbn; repeat rewrite in_app_iff; auto. }
  destruct(@actual_mixed_tree_prefix_has_effects pred nl specs impl rho1 guard body initial count after loc inv
    Contracts Ready1 Prefix1)as[events Effects].
  destruct(mixed_tree_prefix_preserves Effects)as[Frame StoreShape].
  pose proof(@mixed_tree_scope_from_syntax(h(freeze residual))selected pred nl specs impl rho1 guard body initial count after events po
    Effects Sub Scope)as TraceScope.
  destruct(@trace_scoped_heap_preserved(h(freeze residual))selected pred rho1 initial after(project_events events)po
    Local Frame StoreShape Sub TraceScope)as[Sub' Shape].
  assert(models pred nl rho1(havoc_exit_base check selected residual)after)as Base.
  { destruct Residual as[_[_[Env Path]]]. split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
    - eapply mixed_tree_cache_from_syntax; [exact Local|exact Effects|exact Cache].
    - split; [unfold env_matches; rewrite(traced_environment Frame); exact Env|split; [exact Path|constructor]]. }
  intros pc Subc Inv; exists po; split; [exact Base|]. split; [exact Shape|]. split; [exact Sub'|apply Separate; assumption].
Qed.
