From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis MixedTreeFootprints MixedFrameVCSeparation.
Import ListNotations.
Set Implicit Arguments.


Theorem mixed_prefix_frame_vc_separates pred nl specs impl rho check guard body initial count after events s n keep frame inv pc :
  symcheck_sound check ->predicates_local pred ->
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->below n(hformula_vars inv) ->subperm frame(wperm initial) ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter keep(h(freeze s)))(wmem initial)frame ->
  vc_valid pred nl(HVC 0(freeze(fst(loop_seed keep(select_havoc check s(mixed_tree_write_hints body))s n)))
    (mixed_local_frame_goal pred nl(fst(loop_seed keep(select_havoc check s(mixed_tree_write_hints body))s n))inv)) ->
  subperm pc(wperm after) ->mixed_meaning pred nl rho [] after inv pc ->disjoint pc frame.
Proof.
  intros Solver Local Prefix Model Bound Bi Sub Heap VC Subc Inv.
  pose proof(@mixed_tree_analyzed_scope(filter keep(h(freeze s)))pred nl specs rho check s initial body frame Solver Model Heap)as Scope.
  pose proof(@mixed_tree_scope_from_syntax(filter keep(h(freeze s)))(select_havoc check s(mixed_tree_write_hints body))
    pred nl specs impl rho guard body initial count after events frame Prefix Sub Scope)as Trace.
  destruct(mixed_tree_prefix_preserves Prefix)as[Frame Store].
  destruct(@trace_scoped_heap_preserved(filter keep(h(freeze s)))(select_havoc check s(mixed_tree_write_hints body))
    pred rho initial after(project_events events)frame Local Frame Store Sub Trace)as[Subafter Shape].
  eapply mixed_seed_frame_vc_separates; [exact Bound|exact Bi|exact Subafter|exact Shape| | |exact VC|exact Subc|exact Inv].
  - unfold env_matches; rewrite(traced_environment Frame); exact(proj1(proj2(proj2 Model))).
  - exact(proj1(proj2(proj2(proj2 Model)))).
Qed.
