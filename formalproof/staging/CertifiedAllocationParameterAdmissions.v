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
From HybridQCP Require Import CertifiedSupportedObservedParameterReturning CertifiedSupportedObservedReturningPreservation CertifiedSupportedObservedReturningEntry CertifiedSupportedObservedReturningTree CertifiedSupportedObservedSourceTree CertifiedSupportedObservedPrefixSafety CertifiedSupportedObservedPreservation.

From HybridQCP Require Import ObservedContractValuation ScopedObservedReturningPreservation.
From HybridQCP Require Import TreeContractReady FiniteExecution.
From HybridQCP Require Import DeclaredCallArguments ObservedAdmissionContext ScopedContractReadyAgreement ScopedObservedTreeAdmissions.
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import CertifiedAllocationRegions CertifiedAllocatorObservedTree AllocatorObservedTreePreservation AllocatorObservedTreeAdmissions CertifiedAllocatorReturning AllocatorReturningPreservation AllocatorParameterPreservation.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree CertifiedAllocationTreePreservation CertifiedAllocationProgramAdmissions CertifiedAllocationTreeAdmissions CertifiedAllocationReturning CertifiedAllocationReturningPreservation CertifiedAllocationParameterPreservation.
Theorem exec_initialized_scoped_allocation_returning_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness impl ->
 forall body,certified_tree_scoped body ->
 forall loc bindings bs require expression args ensure n log final rho before entry addresses logical private,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post body) ->
 tree_calls_declared callable body ->finite_world before ->
 below n(parameter_vars bs) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 parameters_run rho before bs entry addresses ->
 subperm private(wperm before) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)entry require logical ->
 exec_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tree_contract_ready entry_pre impl rho entry body.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings bs require expression args ensure n log final rho before entry addresses logical private
 Context Admission Typed Fin Params BodyVars Expr Bindings Env Args Require Ensure Actual PrivateSub LogicalSub Apart Pre Checked Valid.
 set(Q:=fun tags next out ll=>observed_ensure_then fuel canonical check table nl bs n out args ensure next loc ll
 (fun logs=>exec_source_certified_allocation_returning_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 loc bindings(symbolic_parameter_slots bs n)tags out body expression args ensure next logs))in *.
 assert(forall tags next,preserves_log(Q tags next))as Keep by(intros tags next out ll; apply observed_ensure_then_keeps; intros logs; apply exec_source_certified_allocation_returning_tree_keeps).
 destruct(@prepare_observed_require_entry_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho before bs n entry addresses private logical args require loc log Q final
 Params Args Require Actual PrivateSub LogicalSub Apart Pre Keep Checked Valid)
 as(rho1 & next & out & tags & owned & ll & lf & Agree & Le & Bound & Model & Wf & Shape & Access & Slots & Run & Vl & Vf).
 unfold Q in Run; apply observed_ensure_then_body in Run as[body_log[EnsureChecked BodyRun]].
 eapply(@source_tree_contract_ready_agree body pre post entry_pre impl rho1 rho entry).
 - intros z H; apply Agree,BodyVars,H.
 - exact(@exec_scoped_certified_allocation_tree_admissions fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls
 body Ready rho1 entry tags out next body_log
 (fun out_tags last after logs=>return_borrowed_post demand fuel canonical check table nl cert lu code loc bindings(symbolic_parameter_slots bs n)out_tags after expression args ensure last logs)lf owned private
 ltac:(eapply observed_context_agree; [exact(bounded_agreement BodyVars Agree)|exact Context])
 ltac:(eapply observed_admission_agree; [exact(bounded_agreement BodyVars Agree)|exact Admission])Typed
 ltac:(eapply parameters_finite; [exact Actual|exact Fin])Model Wf Bound(@below_mono n next _ ltac:(lia)BodyVars)Shape Access
 ltac:(intros out_tags last after logs; apply return_borrowed_post_keeps)BodyRun Vf).

Qed.
Theorem verify_initialized_scoped_allocation_returning_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness impl ->
 forall body,certified_tree_scoped body ->
 forall loc bindings bs require expression args ensure n rho before entry addresses logical private,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post body) ->
 tree_calls_declared callable body ->finite_world before ->
 below n(parameter_vars bs) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 parameters_run rho before bs entry addresses ->
 subperm private(wperm before) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)entry require logical ->
 verify_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n checker=true ->
 tree_contract_ready entry_pre impl rho entry body.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings bs require expression args ensure n rho before entry addresses logical private
 Context Admission Typed Fin Params BodyVars Expr Bindings Env Args Require Ensure Actual PrivateSub LogicalSub Apart Pre Checked.
 unfold verify_initialized_certified_allocation_returning in Checked.
 destruct(exec_initialized_certified_allocation_returning demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression args ensure n[])as[ok logs]eqn:Run.
 apply andb_true_iff in Checked as[-> CheckLog].
 eapply(@exec_initialized_scoped_allocation_returning_admissions fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings bs require expression args ensure n[]logs rho before entry addresses logical private);
 try eassumption.
 eapply accepted_log_valid; eassumption.
Qed.
Theorem verify_scoped_allocation_parameter_function_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness impl ->
 forall body,certified_tree_scoped body ->
 forall loc bindings bs require expression ensure n rho before entry addresses logical private,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post body) ->
 tree_calls_declared callable body ->finite_world before ->
 below n(parameter_vars bs) ->
 below n(borrowed_tree_vars pre post body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
below n(read_formula_vars require) ->below n(read_formula_vars ensure) ->
 parameters_run rho before bs entry addresses ->
 subperm private(wperm before) ->
 subperm logical(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho(map parameter_value bs))before(abstract_parameter_contract bs 0 require)logical ->
 verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 loc bindings bs require body expression ensure n checker=true ->
 tree_contract_ready entry_pre impl rho entry body.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls body Ready loc bindings bs require expression ensure n rho before entry addresses logical private
 Context Admission Typed Fin Params BodyVars Expr Bindings Env Require Ensure Actual PrivateSub LogicalSub Apart Pre Checked.
 unfold verify_certified_allocation_parameter_function in Checked; apply andb_true_iff in Checked as[Types Checked].
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho(map parameter_value bs))entry require logical)as EntryPre.
 { rewrite parameter_argument_values in Pre|-*.
   eapply abstract_parameter_precondition_after_entry;
   [apply recursive_read_predicates_local,Local|exact Demand|exact Actual|apply typed_parameter_contract_locals,Types|exact LogicalSub|exact Pre]. }
 eapply(@verify_initialized_scoped_allocation_returning_admissions fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls
 body Ready loc bindings bs require expression(map parameter_value bs)(abstract_parameter_contract bs 1 ensure)n rho before entry addresses logical private);
 try eassumption.
 - rewrite parameter_argument_variables; exact Params.
 - rewrite abstract_parameter_contract_vars; exact Ensure.
Qed.
