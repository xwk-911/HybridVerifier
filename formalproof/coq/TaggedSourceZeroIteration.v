From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
From HybridQCP Require Import TaggedSourceTreeSoundness HavocFootprintWitness TaggedSourceLoopBody TaggedSourceLoopEntry TaggedSourceLoopExit TaggedSourceLoopOutcome LoopControl.
From HybridQCP Require Import TaggedSourceFrameVC.
From HybridQCP Require Import TaggedSourceHavocResources.
Import ListNotations.
Set Implicit Arguments.
Theorem tagged_zero_iteration_havoc pred nl impl config rho s w n loc inv guard body :
 models pred nl rho s w ->cevaluates rho w guard 0 ->
 tagged_private(config loc s)=tagged_keep_body(config loc s) ->
 tagged_loop_havoc_certificate pred nl impl config rho s w n loc inv guard body.
Proof.
 intros Model Zero Select; constructor.
 - intros count reached Prefix.
   destruct(@false_guard_has_no_iteration(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count reached Zero Prefix)as[-> ->].
   pose proof(@selected_private_context_model pred nl rho(tagged_keep_body(config loc s))s w Model)as PrivateModel.
   destruct(proj1 PrivateModel)as[frame[Sub Heap]].
   exists frame; split; [reflexivity|]; split; [exact Sub|].
   apply heap_implies_havoc_shape,Heap.
 - intros rho1 next consumed residual logical private reads count after Eq SubLogical Trace Meaning PrivateOriginal Apart PrivateResidual Retained
   Agree Le Sub Residual Wf B Empty Prefix Guard Cutpoint.
   destruct(@false_guard_has_no_iteration(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after Zero Prefix)as[-> ->].
   assert(subperm private(wperm w))as Included by(intros a Own; exact(proj1(Retained a Own))).
   exists private,private; split; [reflexivity|]; split; [exact Included|]; split.
   + apply heap_implies_havoc_shape; rewrite <-Select; exact PrivateOriginal.
   + split; [apply heap_implies_havoc_shape,PrivateResidual|]; split; [exact Included|intros a Own; exact Own].
Qed.
