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
From HybridQCP Require Import InitializedReturningEntry SourceEntryWorldTransfer ParameterSourcePrecondition.
From HybridQCP Require Import ParameterContractAbstraction.
From HybridQCP Require Import ParameterContractTyping AbstractedParameterReturning.
From HybridQCP Require Import CallMachineEntryBind CheckedParameterFunction.
Definition parameter_returning_body impl rho bs body expression (context:list nat*cenv) :=
 tagged_returning_machine impl rho body expression
 (literal_cleanup_slots(initialized_parameter_slots bs(fst context)))(snd context).
Definition parameter_prepare rho bs (_:nat)(_:list nat)before(context:list nat*cenv)entry :=
 parameters_run rho before bs entry(fst context) /\snd context=wenv before.
Definition parameter_returning_machine impl rho bs body expression :=
 entry_bind_machine(parameter_prepare rho bs)
 (fun context=>call_initial(parameter_returning_body impl rho bs body expression context))
 (fun context=>call_transition(parameter_returning_body impl rho bs body expression context))
 (fun context=>call_outcome(parameter_returning_body impl rho bs body expression context)).
Theorem parameter_returning_machine_returns_iff impl rho bs body expression fn args before value after :
 machine_returns(parameter_returning_machine impl rho bs body expression)fn args before value after <->
 exists entry addresses middle,parameters_run rho before bs entry addresses /\
 tagged_tree_runs(machine_returns impl)rho entry body middle /\
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after.
Proof.
 unfold parameter_returning_machine; rewrite entry_bind_returns_iff.
 split.
 - intros([addresses saved] & entry & [Prepared Saved] & Returned); cbn in Saved; subst saved.
   change(machine_returns(tagged_returning_machine impl rho body expression
     (literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before))0[]entry value after)in Returned.
   apply tagged_returning_machine_returns_iff in Returned as[middle[Body Return]].
   exists entry,addresses,middle; auto.
 - intros(entry & addresses & middle & Prepared & Body & Return).
   exists(addresses,wenv before),entry; split; [split; [exact Prepared|reflexivity]|].
   change(machine_returns(tagged_returning_machine impl rho body expression
     (literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before))0[]entry value after).
   apply tagged_returning_machine_returns_iff; exists middle; auto.
Qed.
Theorem parameter_returning_machine_safe impl rho bs body expression fn args before :finite_world before ->
 (forall entry addresses,parameters_run rho before bs entry addresses ->
 machine_call_safe(tagged_returning_machine impl rho body expression
   (literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before))0[]entry) ->
 machine_call_safe(parameter_returning_machine impl rho bs body expression)fn args before.
Proof.
 intros Fin Safe; unfold parameter_returning_machine; apply entry_bind_machine_safe.
 - destruct(parameters_progress rho bs Fin)as[entry[addresses Prepared]].
   exists(addresses,wenv before),entry; split; [exact Prepared|reflexivity].
 - intros[addresses saved]entry[Prepared Saved]; cbn in Saved; subst saved.
   exact(Safe entry addresses Prepared).
Qed.
Theorem verify_parameter_function_machine_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker demand declaration_checker impl rho before logical fn args :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(parameter_vars bs) ->below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho (map parameter_value bs))before(abstract_parameter_contract bs 0 require)logical ->subperm logical(wperm before) ->
 verify_parameter_function fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 require body expression post n checker=true ->
 machine_call_safe(parameter_returning_machine impl rho bs body expression)fn args before /\
 forall value after,machine_returns(parameter_returning_machine impl rho bs body expression)fn args before value after ->
 finite_world after /\wenv after=wenv before /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho
 (value::terms_denote rho(map parameter_value bs))after post owned.
Proof.
 intros Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin Pre Sub Accepted.
 assert(forall entry addresses,parameters_run rho before bs entry addresses ->
 tagged_returning_result(recursive_read_predicates canonical table nl)nl specs impl rho entry(wenv before)body expression
 (literal_cleanup_slots(initialized_parameter_slots bs addresses))(map parameter_value bs)post)as All.
 { intros entry addresses Actual.
   exact(@verify_parameter_function_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker demand declaration_checker impl rho before entry addresses logical
   Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin Actual Pre Sub Accepted). }
 split.
 - apply parameter_returning_machine_safe; [exact Fin|]. intros entry addresses Actual.
   exact(proj1(tagged_returning_result_machine(All entry addresses Actual))).
 - intros value after Returned; apply parameter_returning_machine_returns_iff in Returned as(entry & addresses & middle & Prepared & Body & Return).
   destruct(All entry addresses Prepared)as[_ Returns].
   destruct(Returns middle Body)as[_ Postcondition]. exact(Postcondition value after Return).
Qed.
