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
From HybridQCP Require Import ObservedParameterReturning ObservedReturningPreservation.
From HybridQCP Require Import ObservedParameterPreservation.
From HybridQCP Require Import ObservedSupportedCallFrame.
From HybridQCP Require Import CallParameterBinding.
From HybridQCP Require Import CanonicalParameterEntry.
From HybridQCP Require Import CertifiedSupportedObservedParameterReturning CertifiedSupportedObservedReturningPreservation CertifiedSupportedObservedReturningEntry CertifiedSupportedObservedReturningTree CertifiedSupportedObservedParameterPreservation CertifiedSupportedObservedSourceTree CertifiedSupportedObservedPrefixSafety CertifiedSupportedObservedPreservation.

From HybridQCP Require Import ObservedContractValuation ScopedObservedParameterPreservation.
From HybridQCP Require Import RecursiveSourceMachineCompleteness SourceFunctionDispatch RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallSubrelationInterfaces.
From HybridQCP Require Import LocalObservedRecursiveReturns CanonicalScopedObservedFunction.
From HybridQCP Require Import CheckedScopedRecursiveSoundness RecursiveEntrySafety TreeContractReady LocalObservedRecursiveReturns.
From HybridQCP Require Import DeclaredCallArguments ObservedAdmissionContext RecursiveSourceAdmissions CanonicalScopedObservedEntry.
From HybridQCP Require Import CheckedScopedRecursiveSoundness.
From HybridQCP Require Import CheckedScopedRecursiveSafety.
From HybridQCP Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness OpenRecursiveMachineCompleteness OpenRecursiveFiniteness OpenProcedureSignatures OpenLocalObservedContracts CheckedOpenRecursiveContracts OpenSourceAdmissions CheckedOpenRecursiveSafety.
From HybridQCP Require Import FiniteMixedCalls CertifiedAllocationRegions.
From HybridQCPWork Require Import OpenPrimitiveAllocationEvidence CertifiedAllocationReturning CheckedOpenAllocationContracts CheckedOpenAllocationSafety.
(* The whole original AST, real internal/foreign machine, allocator facts and
   both known/unknown region extents share this actual checker. Internal
   allocator classifications use local post/frame fact VCs. Only external
   primitive allocation effects remain an environmental semantic interface.
   Declaration exposure coverage is still explicit and must be connected to
   declaration checking before the full goal can be called complete. *)
Theorem hybrid_qcp_certified_allocation_source_cps_soundness fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select,
 (forall fn,functions fn=None ->external_declared externals fn ->
 observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient(machine_returns E)fn
 (open_source_pre functions externals origins fn)(open_source_post functions externals origins fn)) ->
 (forall fn args before value after,functions fn=None ->external_declared externals fn ->finite_world before ->
 machine_returns E fn args before value after ->finite_world after) ->
 (forall fn args before,functions fn=None ->
 open_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions externals origins fn args before ->machine_call_safe E fn args before) ->
 (forall fn args before value after,functions fn=None ->external_declared externals fn ->flags fn=true ->
 machine_returns E fn args before value after ->allocator_effect(allocation fn)before value after) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns(open_recursive_machine ambient functions(external_declared externals)E)))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(open_source_pre functions externals origins)(open_source_post functions externals origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_declared_open_allocation_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions externals origins allocation regions flags fn f=true) ->
 forall fn signature values before logical private,open_procedure_signature functions externals fn=Some signature ->length values=length(signature_formals signature) ->finite_world before ->
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))ambient values before(open_source_pre functions externals origins fn)logical ->
 machine_call_safe(open_recursive_machine ambient functions(external_declared externals)E)fn values before /\
 forall value after,machine_returns(open_recursive_machine ambient functions(external_declared externals)E)fn values before value after ->
 finite_world after /\protected_call_effect before private after /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl ambient(value::values)after(open_source_post functions externals origins fn)returned /\
 subperm returned(wperm after) /\disjoint returned private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select
 External ExternalFinite ExternalSafe PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS CheckedFunctions fn signature values before logical private Found Count Fin LogicalSub PrivateSub Apart Pre.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 assert(call_updater_sound pred nl(interpreted_call(open_recursive_returns ambient functions(external_declared externals)E))call_update)as CURec.
 { eapply call_updater_subrelation; [|exact CU]. intros callee args initial value after Actual; apply open_recursive_machine_returns_complete,Actual. }
 assert(forall callee,observed_local_partial_contract pred nl demand ambient(machine_returns(open_recursive_machine ambient functions(external_declared externals)E))callee
 (open_source_pre functions externals origins callee)(open_source_post functions externals origins callee))as Contracts.
 { eapply(@checked_open_allocation_machine_contracts fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select External PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS).
   intros callee code0 Lookup; destruct(CheckedFunctions callee code0 Lookup)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
   unfold verify_declared_open_allocation_function in Checked; apply andb_true_iff in Checked as[Typed Raw]. repeat split; assumption. }
 split.
 - eapply(@checked_open_allocation_machine_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select External ExternalFinite ExternalSafe PrimitiveEffects RegionScope Policy WU WS CURec CS DU DS LU LS CheckedFunctions fn values before).
   split; [exact Fin|]. exists signature; split; [exact Found|]. split; [exact Count|]. exists logical; auto.
 - intros value after Actual; split; [eapply open_recursive_machine_returns_finite; [exact ExternalFinite|exact Fin|exact Actual]|].
   exact(Contracts fn ambient values before logical private value after ltac:(intros x H; reflexivity)LogicalSub PrivateSub Apart Pre Actual).
Qed.
