From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import FunctionReturnCleanup FunctionReturnAgreement ParameterCleanup ParameterCleanupCPS BorrowedScopeFrame BorrowedReturnPost BorrowedReturnPostFrame CallMachineReturnBind TaggedReturningMachine TaggedTreePrefixCorrespondence.
From HybridQCP Require Import BorrowedSourceTree.

From HybridQCP Require Import InitializedReturningEntry BorrowedReturningTree ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry.
From HybridQCP Require Import BorrowedParameterEntry.
From HybridQCP Require Import BorrowedRequireEntry.
From HybridQCP Require Import BorrowedReturningEntry ObservedReadPartition ObservedRequireEntry.
From HybridQCP Require Import ObservedReturningTree.
From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedProgram.


From HybridQCP Require Import BoundReadExpressions.

From HybridQCP Require Import FunctionReturnCleanup ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry ParameterCleanupCPS ParameterSourcePrecondition SourceEntryWorldTransfer.
From HybridQCP Require Import BorrowedParameterEntry.

From HybridQCP Require Import ObservedReadPartition ObservedSourceProduction.
From HybridQCP Require Import ObservedRequireEntry ReadArguments ParameterContractAbstraction ParameterContractTyping CheckedParameterFunction ParameterLocalRead.
From HybridQCP Require Import ObservedReturningEntry.
From HybridQCP Require Import ObservedParameterReturning.
From HybridQCP Require Import ObservedSupportedCallFrame.
From HybridQCP Require Import CertifiedSupportedObservedReturningEntry CertifiedSupportedObservedReturningTree CertifiedSupportedObservedSourceTree CertifiedSupportedObservedPrefixSafety CertifiedSupportedObservedPreservation.

From HybridQCP Require Import CertifiedAllocatorObservedTree.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree CertifiedAllocationTreePreservation CertifiedAllocationProgramAdmissions CertifiedAllocationTreeAdmissions.
Definition exec_source_certified_allocation_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings slots tags s body expression args ensure n log :=
 exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select body tags s n log
 (fun out_tags next out ll=>return_borrowed_post demand fuel canonical check table nl cert lu code loc bindings slots out_tags out expression args ensure next ll).
Lemma exec_source_certified_allocation_returning_tree_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings slots tags s body expression args ensure n log :forall v,In v log ->
 In v(snd(exec_source_certified_allocation_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings slots tags s body expression args ensure n log)).
Proof.
 apply exec_certified_allocation_tree_keeps; intros out_tags next out ll; apply return_borrowed_post_keeps.
Qed.

Definition exec_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n log :=
 prepare_observed_require fuel canonical check table nl bs args require n loc log
 (fun tags next entry ll=>observed_ensure_then fuel canonical check table nl bs n entry args ensure next loc ll
 (fun logs=>exec_source_certified_allocation_returning_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings(symbolic_parameter_slots bs n)tags entry body expression args ensure next logs)).
Lemma exec_initialized_certified_allocation_returning_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n log :forall v,In v log ->
 In v(snd(exec_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n log)).
Proof.
 apply prepare_observed_require_keeps; intros tags next out ll; apply observed_ensure_then_keeps; intros logs; apply exec_source_certified_allocation_returning_tree_keeps.
Qed.
Definition verify_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n checker :=
 let '(ok,logs):=exec_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n[]in ok && forallb checker logs.
Definition verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression ensure n checker :=
 parameter_contract_types bs require &&
 verify_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression(map parameter_value bs)(abstract_parameter_contract bs 1 ensure)n checker.
