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
From HybridQCP Require Import CheckedScopedRecursiveSoundness.
From HybridQCP Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness OpenRecursiveMachineCompleteness OpenProcedureSignatures OpenLocalObservedContracts.
From HybridQCP Require Import FiniteMixedCalls CertifiedAllocationRegions.
From HybridQCPWork Require Import CertifiedAllocationReturning CanonicalCertifiedAllocationFunction OpenPrimitiveAllocationEvidence.
Theorem checked_open_allocation_return_contracts fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select,
 (forall fn,functions fn=None ->external_declared externals fn ->
 observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient(machine_returns E)fn
 (open_source_pre functions externals origins fn)(open_source_post functions externals origins fn)) ->
 (forall fn args before value after,functions fn=None ->external_declared externals fn ->flags fn=true ->
 machine_returns E fn args before value after ->allocator_effect(allocation fn)before value after) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(open_recursive_returns ambient functions(external_declared externals)E))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(open_source_pre functions externals origins)(open_source_post functions externals origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (open_source_pre functions externals origins)(open_source_post functions externals origins)allocation regions(foreign_allocator_enabled functions flags)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker=true) ->
 forall fn,observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient
 (open_recursive_returns ambient functions(external_declared externals)E)fn(open_source_pre functions externals origins fn)(open_source_post functions externals origins fn).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select
 External PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(pre:=open_source_pre functions externals origins)in *.
 set(post:=open_source_post functions externals origins)in *.
 apply open_local_observed_contract_closure; [exact External|].
 intros R Included Contracts fn values before value after f bs entry addresses middle Found Bind Params Body Return.
 intros rho logical private Agreement LogicalSub PrivateSub Apart Pre.
 apply agree_app in Agreement as[PreAgree PostAgree].
 assert(pre fn=checked_function_pre(origins fn)f)as PreDefinition by(apply open_source_pre_internal; exact Found).
 assert(post fn=checked_function_post(origins fn)f)as PostDefinition by(apply open_source_post_internal; exact Found).
 assert(read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(pre fn)logical)as AmbientPre.
 { apply(@read_source_agree(pre fn)pred(supported_nl nl demand(wperm before))ambient rho values before logical PreAgree); exact Pre. }
 rewrite PreDefinition in AmbientPre.
 destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
 assert(call_updater_sound pred nl(interpreted_call R)call_update)as Update.
 { eapply call_updater_subrelation; [exact Included|exact CU]. }
 pose proof(@canonical_scoped_certified_allocation_return_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 R pre post allocation regions(foreign_allocator_enabled functions flags)cert keep select write_update call_update du lu code config own_select Policy
 ltac:(intros callee args initial result returned Enabled Actual;
 eapply(@open_returns_primitive_allocation_evidence ambient functions externals E flags allocation PrimitiveEffects); [exact Enabled|apply Included,Actual])
 RegionScope WU WS Update CS DU DS LU LS
 (origins fn)(function_formals f)(function_require f)(function_body f)(function_return f)(function_ensure f)
 Scoped BodyVars Expr Require Ensure Checked ambient values bs before entry addresses middle value after logical private
 ltac:(apply local_observed_contract_context; exact Contracts)Bind Params LogicalSub PrivateSub Apart AmbientPre Body Return)as Result.
 destruct Result as[Effect[returned[Meaning[Sub Separate]]]]; split; [exact Effect|]. exists returned; split; [|auto].
 change(read_source_meaning pred nl ambient(value::values)after(checked_function_post(origins fn)f)returned)in Meaning.
 rewrite <-PostDefinition in Meaning.
 apply(@read_source_agree(post fn)pred nl ambient rho(value::values)after returned PostAgree); exact Meaning.
Qed.

Theorem checked_open_allocation_machine_contracts fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select,
 (forall fn,functions fn=None ->external_declared externals fn ->
 observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient(machine_returns E)fn
 (open_source_pre functions externals origins fn)(open_source_post functions externals origins fn)) ->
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
 verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (open_source_pre functions externals origins)(open_source_post functions externals origins)allocation regions(foreign_allocator_enabled functions flags)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker=true) ->
 forall fn,observed_local_partial_contract(recursive_read_predicates canonical table nl)nl demand ambient
 (machine_returns(open_recursive_machine ambient functions(external_declared externals)E))fn(open_source_pre functions externals origins fn)(open_source_post functions externals origins fn).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select
 External PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 apply open_local_observed_machine_contract.
 eapply(@checked_open_allocation_return_contracts fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select External PrimitiveEffects RegionScope Policy WU WS);
 [|exact CS|exact DU|exact DS|exact LU|exact LS|exact CheckedFunctions].
 eapply call_updater_subrelation; [|exact CU]. intros fn values before value after Actual; apply open_recursive_machine_returns_complete,Actual.
Qed.
