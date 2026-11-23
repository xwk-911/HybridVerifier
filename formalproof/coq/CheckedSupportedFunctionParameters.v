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
Definition verify_checked_supported_function_parameters demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker :=
 parameter_contract_types bs require &&
 verify_checked_supported_function demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings
 (symbolic_parameter_slots bs n)(parameter_entry bs n)require body expression(map parameter_value bs)post(n+length bs)checker.

Section SupportedParameters.
Variable frame:permission.
Variable call_pre:nat->list nat->world->Prop.
Theorem verify_initialized_checked_function_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression args post n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->below n(terms_vars args) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->parameters_run rho before bs entry addresses ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)entry require logical ->subperm logical(wperm before) ->
 verify_checked_supported_function demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings(symbolic_parameter_slots bs n)(parameter_entry bs n)
 require body expression args post(n+length bs)checker=true ->
 supported_returning_result call_pre(recursive_read_predicates canonical table nl)nl demand specs(frame_projected_returns frame impl)rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args post.
Proof.
 intros Interfaces Checker Resources Params BodyVars Expr Bindings Env Args Require Post Fin Actual Pre Sub Accepted.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct(@parameter_entry_with_slots_setup(recursive_read_predicates canonical table nl)nl rho before bs n entry addresses logical
 (@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))Params Actual Sub)
 as(rho1 & private & Agree & Model & Wf & Bound & Heap & SubPrivate & Separate & SlotEqual).
 eapply(@supported_returning_result_rebase_slots call_pre(recursive_read_predicates canonical table nl)nl demand specs(frame_projected_returns frame impl)rho rho1 entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(symbolic_parameter_slots bs n)args post n);
 [exact Agree|exact BodyVars|exact Expr|rewrite literal_cleanup_slot_values; symmetry; exact SlotEqual|exact Args|exact Post|].
 eapply(@verify_checked_supported_function_sound frame call_pre fuel canonical check table nl cert wu cu du lu specs code config loc bindings(symbolic_parameter_slots bs n)(parameter_entry bs n)
 require body expression args post(n+length bs)demand declaration_checker checker impl rho1 entry(wenv before)logical private);
 try eassumption.
 - eapply parameters_finite; eassumption.
 - exact(@below_mono n(n+length bs)_ ltac:(lia)BodyVars).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Expr).
 - apply symbolic_parameter_slots_bounded.
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Bindings).
 - eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env].
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Args).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Require).
 - exact(@below_mono n(n+length bs)_ ltac:(lia)Post).
 - rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree)).
   apply(@read_source_agree require(recursive_read_predicates canonical table nl)nl rho rho1(terms_denote rho args)entry logical(bounded_agreement Require Agree)),Pre.
 - intros z Own; apply(parameters_permissions Actual z); left; apply Sub,Own.
Qed.

Theorem verify_abstracted_checked_function_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression args post n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->below n(terms_vars args) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->parameters_run rho before bs entry addresses ->
 terms_denote rho args=map(fun b=>denote rho(parameter_value b))bs ->
 (forall x,In x(source_local_names(abstract_parameter_contract bs 0 require)) ->~In x(map parameter_name bs)) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before(abstract_parameter_contract bs 0 require)logical ->subperm logical(wperm before) ->
 verify_checked_supported_function demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings(symbolic_parameter_slots bs n)(parameter_entry bs n)
 require body expression args post(n+length bs)checker=true ->
 supported_returning_result call_pre(recursive_read_predicates canonical table nl)nl demand specs(frame_projected_returns frame impl)rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))args post.
Proof.
 intros Interfaces Checker Resources Params BodyVars Expr Bindings Env Args Require Post Fin Actual Values Locals Pre Sub Accepted.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)entry require logical)as EntryPre.
 { rewrite Values in Pre |- *.
   eapply abstract_parameter_precondition_after_entry;
   [exact(@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))|
    exact(source_checked_supported_demand Base)|exact Actual|exact Locals|exact Sub|exact Pre]. }
 exact(@verify_initialized_checked_function_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression args post n checker demand declaration_checker impl rho before entry addresses logical
 Interfaces Checker Resources Params BodyVars Expr Bindings Env Args Require Post Fin Actual EntryPre Sub Accepted).
Qed.

Theorem verify_checked_supported_function_parameters_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker demand declaration_checker impl rho before entry addresses logical :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->parameters_run rho before bs entry addresses ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho (map parameter_value bs))before(abstract_parameter_contract bs 0 require)logical ->subperm logical(wperm before) ->
 verify_checked_supported_function_parameters demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 require body expression post n checker=true ->
 supported_returning_result call_pre(recursive_read_predicates canonical table nl)nl demand specs(frame_projected_returns frame impl)rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(map parameter_value bs) post.
Proof.
 intros Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin Actual Pre Sub Accepted.
 unfold verify_checked_supported_function_parameters in Accepted; apply andb_true_iff in Accepted as[Types Accepted].
 eapply verify_abstracted_checked_function_sound;
 [exact Interfaces|exact Checker|exact Resources|exact Params|exact BodyVars|exact Expr|
  exact Bindings|exact Env|rewrite parameter_argument_variables; exact Params|
  exact Require|exact Post|exact Fin|exact Actual|apply parameter_argument_values|
  apply typed_parameter_contract_locals; exact Types|exact Pre|exact Sub|exact Accepted].
Qed.

End SupportedParameters.
