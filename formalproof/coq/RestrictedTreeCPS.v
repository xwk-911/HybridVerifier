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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTreeSoundness TaggedSourceTreeEffects PartitionedSourcePreconditions.
From HybridQCP Require Import TaggedSourceTreeReadiness TaggedSourceSyntaxResources.
From HybridQCP Require Import TaggedSourceSyntaxSoundness.
From HybridQCP Require Import TaggedSourceEntryResources.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady TaggedSourcePrefixAgreement TaggedSourcePartialTreeInterface.
From HybridQCP Require Import CPSProgramContractReady CPSProgramSourceReady TreeContractReady ContractTreeInterface.
From HybridQCP Require Import SupportedTreeExec SupportedTreeInterface SupportedProgramSourceReady SupportedProgramReady.
From HybridQCP Require Import RestrictedWorldSteps ProjectedCallRelation.
From HybridQCP Require Import RestrictedTreeSimulation SupportedTreeReady.
Theorem exec_supported_tree_restricted_sound call_pre demand fuel canonical table nl impl cert check wu cu du lu specs code config s small full rho n log Q final checker frame body :
 tagged_supported_tree_interfaces call_pre canonical table nl cert check wu cu du lu specs(frame_projected_returns frame impl)demand checker ->
 (forall fn args small_before full_before value after,frame_restricted_world frame small_before full_before ->call_pre fn args small_before ->
 impl fn args full_before value after ->subperm frame(wperm after)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->
 heap_wf(freeze s) ->bounded_state n s ->below n(tagged_tree_vars specs body) ->finite_world full ->
 (forall next,preserves_log(Q next)) ->
 exec_supported_tree demand fuel canonical table nl cert check wu cu du lu specs code config s body n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall after,tagged_tree_runs impl rho full body after ->exists small_after,
 frame_restricted_world frame small_after after /\program_post(recursive_read_predicates canonical table nl)nl rho n small_after Q.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Vars Fin Keep Run Valid after Actual.
 destruct(@exec_supported_tree_entry_sound fuel canonical table call_pre body nl(frame_projected_returns frame impl)cert check wu cu du lu specs code config s small rho n log Q final demand checker
 Interfaces Resources Model Wf Bound Vars(@restriction_finite frame small full Rel Fin)Keep Run Valid)as[Ready All].
 destruct(@tagged_tree_runs_projected frame impl call_pre rho Calls full body after Actual small Rel(proj1 Ready))as[small_after[SmallRun Related]].
 exists small_after; split; [exact Related|apply All,SmallRun].
Qed.
