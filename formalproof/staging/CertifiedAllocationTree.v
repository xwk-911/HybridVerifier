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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety
 TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import BorrowedSourceTree ConsumeBounds ObservedReadPartition ObservedProgramFrameSound ObservedProgram ObservedPrefixSafety.
From HybridQCP Require Import ObservedTreeReadiness ObservedLoopExecutor ObservedLoopSafety ObservedRewrite.

From HybridQCP Require Import ObservedSourceTree.
From HybridQCP Require Import ObservedSupportedCallFrame SupportedObservedProgram SupportedObservedPrefixSafety.
From HybridQCP Require Import BorrowedScopeCPSFrame.
From HybridQCP Require Import CertifiedSupportedObservedLoop CertifiedSupportedObservedReadiness SupportedObservedTreeEffects.
From HybridQCP Require Import AllocatorObservedProgram.
(* Source-level execution retains the actual AST at the while call, so the
   frozen resource certificate describes that exact body, including nesting. *)
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness.
Fixpoint exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive
 (config:tagged_loop_configuration)own_select(p:tagged_statement)tags s n log(Q:access_continuation) :=match p with
 |TProgram p=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select wu cu code pre post allocation regions primitive tags s p n log Q
 |TSequence a b=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select a tags s n log
 (fun ts next st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select b ts st next ll Q)
 |TConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
 (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select a tags st(next_symbol out)ll Q)
 (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select b tags st(next_symbol out)ll Q)(output_log out))
 |TLocal loc x T body=>borrowed_scope_cps fuel(recursive_read_predicates canonical table nl)check table du lu code loc x T tags s n log
 (fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select body ts st next ll K)Q
 |TWhile loc invariant guard body=>let cfg:=config loc s in
 exec_certified_supported_loop demand fuel canonical check table nl cert(tagged_keep_body cfg)(tagged_keep_consume cfg)(tagged_modified cfg)(tagged_private cfg)
 loc pre body(fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select body ts st next ll K)
 tags s invariant guard n log Q
 |TRewrite loc lhs rhs choose upd=>observed_rewrite_executor(recursive_read_predicates canonical table nl)nl cert check code own_select loc lhs rhs choose upd tags s n log Q end.
Theorem exec_certified_allocation_tree_keeps demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select :
 forall p,access_tree_keeps(fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select wu cu du lu code pre post allocation regions primitive config own_select p tags s n log Q).
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd];
 intros tags s n log Q Keep v Member; cbn[exec_certified_allocation_tree].
 - apply exec_access_program_keeps; [apply prepared_access_assignment_keeps|apply certified_allocation_access_call_keeps|exact Keep|exact Member].
 - apply IHa; [intros ts next st ll; apply IHb,Keep|exact Member].
 - apply ceval_keeps_log; [|exact Member]. intros out u Hu; apply branch_keeps_log;
   [intros st ll; apply IHa,Keep|intros st ll; apply IHb,Keep|exact Hu].
 - apply borrowed_scope_keeps; [exact IH|exact Keep|exact Member].
 - apply exec_certified_supported_loop_keeps; [exact IH|exact Keep|exact Member].
 - apply observed_rewrite_executor_keeps; assumption.
Qed.
