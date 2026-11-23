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
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import CertifiedAllocationRegions CertifiedAllocatorObservedTree AllocatorObservedTreePreservation AllocatorObservedTreeAdmissions CertifiedAllocatorReturning AllocatorReturningPreservation AllocatorParameterPreservation AllocatorParameterAdmissions.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree CertifiedAllocationTreePreservation CertifiedAllocationProgramAdmissions CertifiedAllocationTreeAdmissions CertifiedAllocationReturning CertifiedAllocationReturningPreservation CertifiedAllocationParameterPreservation CertifiedAllocationParameterAdmissions.
Theorem canonical_scoped_certified_allocation_return_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 forall origin formals require body expression ensure,
 certified_tree_scoped body ->
 below origin(borrowed_tree_vars pre post body) ->below origin(cexpr_vars expression) ->
 below origin(read_formula_vars require) ->below origin(read_formula_vars ensure) ->
 verify_certified_allocation_parameter_function demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select
 0[](canonical_call_parameters formals origin)require body expression ensure(origin+length formals)checker=true ->
 forall rho values actual before entry addresses middle value after logical private,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 bind_call_parameters formals values=Some actual ->parameters_run rho before actual entry addresses ->
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before
 (abstract_parameter_contract(canonical_call_parameters formals origin)0 require)logical ->
 tagged_tree_runs impl rho entry body middle ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots actual addresses))(wenv before)value after ->
 protected_call_effect before private after /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::values)after
 (abstract_parameter_contract(canonical_call_parameters formals origin)1 ensure)returned /\subperm returned(wperm after) /\disjoint returned private.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS origin formals require body expression ensure Ready BodyVars Expr Require Ensure Checked
 rho values actual before entry addresses middle value after logical private Context Bind Params LogicalSub PrivateSub Apart Pre Body Return.
 destruct(@canonical_actual_parameter_entry rho formals values actual origin before entry addresses Bind Params)
 as[rho1[Agree[Arguments[Params1 Slots]]]].
 assert(read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho1 values before
 (abstract_parameter_contract(canonical_call_parameters formals origin)0 require)logical)as Pre1.
 { apply(@read_source_agree(abstract_parameter_contract(canonical_call_parameters formals origin)0 require)_ _ rho rho1 values before logical).
   - rewrite abstract_parameter_contract_vars; exact(bounded_agreement Require Agree).
   - exact Pre. }
 rewrite <-Arguments in Pre1.
 pose proof(@verify_scoped_allocation_parameter_function_post_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS
 body Ready 0[](canonical_call_parameters formals origin)require expression ensure(origin+length formals)rho1 before entry addresses logical private
 ltac:(eapply observed_context_agree; [exact(bounded_agreement BodyVars Agree)|exact Context])
 (canonical_parameters_bounded formals origin)
 (@below_mono origin(origin+length formals)_ ltac:(lia)BodyVars)(@below_mono origin(origin+length formals)_ ltac:(lia)Expr)
 ltac:(intros x F; contradiction)ltac:(constructor)
 (@below_mono origin(origin+length formals)_ ltac:(lia)Require)(@below_mono origin(origin+length formals)_ ltac:(lia)Ensure)
 Params1 PrivateSub LogicalSub Apart Pre1 Checked)as Result.
 assert(tagged_tree_runs impl rho1 entry body middle)as Body1 by(eapply(@borrowed_tree_runs_agree pre post); [exact Body|exact(bounded_agreement BodyVars Agree)]).
 assert(return_cleanup_executes rho1 middle expression(literal_cleanup_slots(initialized_parameter_slots(canonical_call_parameters formals origin)addresses))(wenv before)value after)as Return1.
 { eapply return_cleanup_rebase_slots; [exact(bounded_agreement Expr Agree)| |exact Return].
   rewrite !literal_cleanup_slot_values; symmetry; exact Slots. }
 destruct(proj2(Result middle Body1)value after Return1)as[Env[returned[Sub[Separate[Meaning Effect]]]]].
 rewrite Arguments in Meaning.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho(value::values)after
 (abstract_parameter_contract(canonical_call_parameters formals origin)1 ensure)returned)as Meaning0.
 { apply(@read_source_agree(abstract_parameter_contract(canonical_call_parameters formals origin)1 ensure)_ _ rho rho1(value::values)after returned).
   - rewrite abstract_parameter_contract_vars; exact(bounded_agreement Ensure Agree).
   - exact Meaning. }
 split.
 - constructor.
   + intros a Own; rewrite(parameters_memory Params a(PrivateSub a Own)); exact(proj1 Effect a Own).
   + exact(proj2 Effect).
   + exact Env.
 - exists returned; split; [|auto].
   eapply supported_source_world_transfer; [apply recursive_read_predicates_local,Local|exact Demand| |exact Sub|exact Meaning0].
   split; [intros a Own; exact Own|]. split; [intros a Own; reflexivity|intros x H a Binding; exact Binding].
Qed.
