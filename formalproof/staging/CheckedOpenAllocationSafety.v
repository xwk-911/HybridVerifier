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
From HybridQCP Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineCompleteness OpenRecursiveEntrySafety OpenRecursiveFiniteness OpenProcedureSignatures OpenLocalObservedContracts CheckedOpenRecursiveContracts OpenSourceAdmissions.
From HybridQCP Require Import FiniteMixedCalls CertifiedAllocationRegions.
From HybridQCPWork Require Import CertifiedAllocationReturning CanonicalCertifiedAllocationEntry OpenPrimitiveAllocationEvidence CheckedOpenAllocationContracts.
Definition verify_declared_open_allocation_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions externals origins allocation regions flags fn f :=
 check_open_tree_call_arguments functions externals(function_body f) &&
 verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code
 (open_source_pre functions externals origins)(open_source_post functions externals origins)allocation regions(foreign_allocator_enabled functions flags)config own_select
 0[](canonical_call_parameters(function_formals f)(origins fn))(function_require f)(function_body f)(function_return f)(function_ensure f)
 (origins fn+length(function_formals f))checker.
Theorem checked_open_allocation_entry_certificate fuel canonical check table nl demand checker :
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
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(open_recursive_returns ambient functions(external_declared externals)E))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(open_source_pre functions externals origins)(open_source_post functions externals origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_declared_open_allocation_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions externals origins allocation regions flags fn f=true) ->
 open_recursive_entry_certificate(open_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions externals origins)ambient functions(external_declared externals)E.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select
 External ExternalFinite ExternalSafe PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS CheckedFunctions.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(pre:=open_source_pre functions externals origins)in *.
 set(post:=open_source_post functions externals origins)in *.
 set(entry_pre:=open_source_admission pred nl demand ambient functions externals origins).
 assert(forall fn,observed_local_partial_contract pred nl demand ambient(open_recursive_returns ambient functions(external_declared externals)E)fn(pre fn)(post fn))as Contracts.
 { eapply(@checked_open_allocation_return_contracts fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select External PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS).
   intros fn f Found; destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
   unfold verify_declared_open_allocation_function in Checked; apply andb_true_iff in Checked as[Typed Raw].
   repeat split; assumption. }
 intros fn values before Admission; destruct(functions fn)as[f|]eqn:Found.
 - destruct Admission as[Fin[signature[Signature[Count[logical[Sub Pre]]]]]].
   unfold open_procedure_signature in Signature; rewrite Found in Signature; inversion Signature; subst signature.
   change(length values=length(function_formals f))in Count.
   assert(exists bs,bind_call_parameters(function_formals f)values=Some bs)as[bs Bind]by(apply bind_call_parameters_exists; symmetry; exact Count).
   exists bs; split; [exact Bind|]. split; [apply parameters_progress,Fin|].
 intros entry addresses Params.
 destruct(CheckedFunctions fn f Found)as(Scoped & BodyVars & Expr & Require & Ensure & Checked).
 unfold verify_declared_open_allocation_function in Checked; apply andb_true_iff in Checked as[Typed Raw].
 apply check_open_tree_call_arguments_iff in Typed.
 assert(pre fn=checked_function_pre(origins fn)f)as PreDefinition by(apply open_source_pre_internal; exact Found).
 change(read_source_meaning pred(supported_nl nl demand(wperm before))ambient values before(pre fn)logical)in Pre.
 rewrite PreDefinition in Pre.
 destruct(@canonical_scoped_certified_allocation_entry_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 (open_recursive_returns ambient functions(external_declared externals)E)(open_declared_callable functions externals)entry_pre pre post allocation regions(foreign_allocator_enabled functions flags)cert keep select write_update call_update du lu code config own_select
 Policy(@open_returns_primitive_allocation_evidence ambient functions externals E flags allocation PrimitiveEffects)RegionScope WU WS CU CS DU DS LU LS(@open_recursive_returns_finite ambient functions(external_declared externals)E ExternalFinite)
 (origins fn)(function_formals f)(function_require f)(function_body f)(function_return f)(function_ensure f)
 Scoped BodyVars Expr Require Ensure Raw ambient values bs before entry addresses logical(fun _=>False)
 ltac:(apply local_observed_contract_context; exact Contracts)
 ltac:(apply open_source_admission_context)Typed Fin Bind Params Sub
 ltac:(intros a H; contradiction)ltac:(intros a Own H; exact H)Pre)as[Ready Returns].
 split; [apply tree_contract_open_ready; exact Ready|exact Returns].
 - split.
   + destruct Admission as[Fin[signature[Signature Rest]]]; unfold open_procedure_signature in Signature; rewrite Found in Signature.
     exists signature; exact Signature.
   + eapply ExternalSafe; eassumption.
Qed.

Theorem checked_open_allocation_machine_safe fuel canonical check table nl demand checker :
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
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(open_recursive_returns ambient functions(external_declared externals)E))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall fn f,functions fn=Some f ->
 certified_tree_scoped(function_body f) /\
 below(origins fn)(borrowed_tree_vars(open_source_pre functions externals origins)(open_source_post functions externals origins)(function_body f)) /\
 below(origins fn)(cexpr_vars(function_return f)) /\below(origins fn)(read_formula_vars(function_require f)) /\below(origins fn)(read_formula_vars(function_ensure f)) /\
 verify_declared_open_allocation_function demand fuel canonical check table nl cert keep select write_update call_update du lu code config own_select checker functions externals origins allocation regions flags fn f=true) ->
 forall fn values before,open_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions externals origins fn values before ->
 machine_call_safe(open_recursive_machine ambient functions(external_declared externals)E)fn values before.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage ambient functions externals origins E allocation regions flags cert keep select write_update call_update du lu code config own_select
 External ExternalFinite ExternalSafe PrimitiveEffects RegionScope Policy WU WS CU CS DU DS LU LS CheckedFunctions fn values before Pre.
 apply(@open_recursive_entry_certified_safe(open_source_admission(recursive_read_predicates canonical table nl)nl demand ambient functions externals origins)ambient functions(external_declared externals)E fn values before);
 [|exact Pre].
 eapply checked_open_allocation_entry_certificate; eassumption.
Qed.
