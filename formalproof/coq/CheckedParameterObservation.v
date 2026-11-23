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
From HybridQCP Require Import TaggedSourcePartialTreeSoundness FunctionReturnCleanup FunctionReturnSourcePost ParameterCleanup ParameterCleanupCPS.
From HybridQCP Require Import FunctionReturnAgreement.
From HybridQCP Require Import TaggedSourceWellFormed.
From HybridQCP Require Import TaggedReturningBody TaggedReturningMachine CallMachineReturnBind.
From HybridQCP Require Import ParameterInitialization ParameterVerify ParameterCleanupEntry.
From HybridQCP Require Import TaggedReturningEntry ParameterInitializationSlots.
From HybridQCP Require Import InitializedReturningEntry CPSProgramContractReady TreeContractReady ContractTreeInterface.
From HybridQCP Require Import SupportedReturningEntry.
From HybridQCP Require Import InitializedSupportedReturning ParameterContractAbstraction ParameterContractTyping CheckedParameterFunction SourceEntryWorldTransfer ParameterSourcePrecondition.
From HybridQCP Require Import SupportedFunctionEntry SupportedTreeInterface SupportedProgramReady.
From HybridQCP Require Import ProjectedCallRelation CheckedSupportedTreeInterface CheckedSupportedProgram.
From HybridQCP Require Import CheckedSupportedFunctionEntry.
From HybridQCP Require Import RestrictedWorldSteps SeparatedSourceExit.
From HybridQCP Require Import RestrictedParameterSourceSetup CheckedEntryObservation.
Theorem verified_parameter_function_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression args post n checker impl rho before entry addresses frame middle value after target outer logical :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(terms_vars args) ->below n(read_formula_vars require) ->below n(read_formula_vars post) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 subperm frame(wperm before) ->subperm logical(wperm before) ->disjoint logical frame ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)(world_without_permission entry frame)require logical ->
 verify_checked_supported_function demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings
 (symbolic_parameter_slots bs n)(parameter_entry bs n)require body expression args post(n+length bs)checker=true ->
 tagged_tree_runs impl rho entry body middle ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 subperm outer frame ->frame_restricted_world outer target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Params BodyVars Expr Bindings Env Args Require Post Fin Actual FrameSub LogicalSub Apart Pre Accepted Body Return Include Target.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct(@parameter_entry_restricted_source_setup(recursive_read_predicates canonical table nl)nl rho before bs n entry addresses frame logical
 (@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))Params Actual FrameSub LogicalSub Apart)
 as(rho1 & private & Agree & Model & Wf & Bound & Heap & SubPrivate & SubLogical & Separate & Slots).
 assert(frame_restricted_world frame(world_without_permission entry frame)entry)as Rel.
 { apply restrict_world_initial; intros a Own; apply(parameters_permissions Actual a); left; apply FrameSub,Own. }
 assert(tagged_tree_runs impl rho1 entry body middle)as Body1.
 { eapply tagged_tree_runs_agree; [exact Body|exact(bounded_agreement BodyVars Agree)]. }
 assert(return_cleanup_executes rho1 middle expression(symbolic_parameter_slots bs n)(wenv before)value after)as Return1.
 { destruct Return as[Eval Cleanup]; split.
   - eapply cevaluates_agree; [exact(bounded_agreement Expr Agree)|exact Eval].
   - rewrite Slots; rewrite literal_cleanup_slot_values in Cleanup; exact Cleanup. }
 assert(env_matches rho1 bindings(wenv before))as Saved by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]).
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1 args)(world_without_permission entry frame)require logical)as Pre1.
 { rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree)).
   apply(@read_source_agree require(recursive_read_predicates canonical table nl)nl rho rho1(terms_denote rho args)(world_without_permission entry frame)logical(bounded_agreement Require Agree)),Pre. }
 destruct(@verified_function_entry_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings
 (symbolic_parameter_slots bs n)(parameter_entry bs n)body expression args post(n+length bs)checker impl rho1(world_without_permission entry frame)entry(wenv before)frame middle value after target outer require logical private
 Interfaces Calls Resources Rel Model Wf Bound ltac:(eapply parameters_finite; eassumption)
 (@below_mono n(n+length bs)_ ltac:(lia)BodyVars)(@below_mono n(n+length bs)_ ltac:(lia)Expr)(symbolic_parameter_slots_bounded bs n)
 (@below_mono n(n+length bs)_ ltac:(lia)Bindings)Saved(@below_mono n(n+length bs)_ ltac:(lia)Args)
 (@below_mono n(n+length bs)_ ltac:(lia)Post)(@below_mono n(n+length bs)_ ltac:(lia)Require)
 Pre1 Heap SubLogical SubPrivate Separate Accepted Body1 Return1 Include Target)
 as[owned[Meaning[Sub Away]]].
 exists owned; split; [|split; assumption].
 rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
 apply(@read_source_agree post(recursive_read_predicates canonical table nl)nl rho rho1(value::terms_denote rho args)target owned(bounded_agreement Post Agree)),Meaning.
Qed.

From HybridQCP Require Import RestrictedParameterContract CheckedSupportedFunctionParameters.
Theorem verified_abstract_parameter_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker impl rho before entry addresses frame middle value after target outer logical :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->
 finite_world before ->parameters_run rho before bs entry addresses ->
 subperm frame(wperm before) ->subperm logical(wperm before) ->disjoint logical frame ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm(world_without_permission before frame)))rho(terms_denote rho(map parameter_value bs))(world_without_permission before frame)(abstract_parameter_contract bs 0 require)logical ->
 verify_checked_supported_function_parameters demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker=true ->
 tagged_tree_runs impl rho entry body middle ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 subperm outer frame ->frame_restricted_world outer target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho(map parameter_value bs))target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Params BodyVars Expr Bindings Env Require Post Fin Actual FrameSub LogicalSub Apart Pre Accepted Body Return Include Target.
 unfold verify_checked_supported_function_parameters in Accepted; apply andb_true_iff in Accepted as[Types Accepted].
 assert(subperm logical(wperm(world_without_permission before frame)))as RestrictedSub.
 { intros a Own; split; [apply LogicalSub,Own|exact(Apart a Own)]. }
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho(map parameter_value bs))(world_without_permission entry frame)require logical)as EntryPre.
 { rewrite parameter_argument_values in Pre|-*.
   eapply abstract_parameter_precondition_restricted_entry;
   [exact(@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))|
    exact(source_checked_supported_demand Base)|exact Actual|exact FrameSub|
    apply typed_parameter_contract_locals; exact Types|exact RestrictedSub|exact Pre]. }
 eapply verified_parameter_function_projected_post;
 [exact Interfaces|exact Calls|exact Resources|exact Params|exact BodyVars|exact Expr|exact Bindings|exact Env|
  rewrite parameter_argument_variables; exact Params|exact Require|exact Post|exact Fin|exact Actual|
  exact FrameSub|exact LogicalSub|exact Apart|exact EntryPre|exact Accepted|exact Body|exact Return|exact Include|exact Target].
Qed.
