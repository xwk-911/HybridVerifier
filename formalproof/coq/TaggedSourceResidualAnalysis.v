From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeEffects TaggedSourceTreeFrames PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTreeAnalysis.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import TaggedSourceEffectAgreement TaggedSourceTreeFootprints.
Theorem tagged_residual_scope_from_syntax pred nl specs impl rho rho1 guard body initial count after events selected residual private :
 tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
 agree_on(cexpr_vars guard++tagged_tree_vars specs body)rho rho1 ->subperm private(wperm initial) ->
 tagged_tree_scoped_heap selected pred nl specs rho1(wenv initial)body(h(freeze residual))(wmem initial)private ->
 trace_scoped_heap selected pred rho1(project_events events)(h(freeze residual))(wmem initial)private.
Proof.
 intros Effects Agree Sub Scope.
 eapply tagged_tree_scope_from_syntax; [|exact Sub|exact Scope].
 eapply tagged_tree_effect_prefix_agree; eassumption.
Qed.
