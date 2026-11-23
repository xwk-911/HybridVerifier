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
From HybridQCP Require Import CallParameterBinding ParameterReturningMachine.
Definition call_parameters_prepare formals (_:nat)values (before:world) bs entry :=
 bind_call_parameters formals values=Some bs /\entry=before.
Definition actual_parameter_call_machine impl rho formals body expression :=
 entry_bind_machine(call_parameters_prepare formals)
 (fun bs=>call_initial(parameter_returning_machine impl rho bs body expression))
 (fun bs=>call_transition(parameter_returning_machine impl rho bs body expression))
 (fun bs=>call_outcome(parameter_returning_machine impl rho bs body expression)).
Theorem actual_parameter_call_returns_iff impl rho formals body expression fn values before value after :
 machine_returns(actual_parameter_call_machine impl rho formals body expression)fn values before value after <->
 exists bs entry addresses middle,bind_call_parameters formals values=Some bs /\
 parameters_run rho before bs entry addresses /\tagged_tree_runs(machine_returns impl)rho entry body middle /\
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after.
Proof.
 unfold actual_parameter_call_machine; rewrite entry_bind_returns_iff.
 split.
 - intros(bs & initial & [Bound Eq] & Returned); subst initial.
   change(machine_returns(parameter_returning_machine impl rho bs body expression)fn values before value after)in Returned.
   apply parameter_returning_machine_returns_iff in Returned as(entry & addresses & middle & Run & Body & Return).
   exists bs,entry,addresses,middle; auto.
 - intros(bs & entry & addresses & middle & Bound & Run & Body & Return).
   exists bs,before; split; [split; [exact Bound|reflexivity]|].
   change(machine_returns(parameter_returning_machine impl rho bs body expression)fn values before value after).
   apply parameter_returning_machine_returns_iff; exists entry,addresses,middle; auto.
Qed.
Theorem actual_parameter_call_safe impl rho formals body expression fn values before :
 length formals=length values ->
 (forall bs,bind_call_parameters formals values=Some bs ->
 machine_call_safe(parameter_returning_machine impl rho bs body expression)fn values before) ->
 machine_call_safe(actual_parameter_call_machine impl rho formals body expression)fn values before.
Proof.
 intros Arity Safe; unfold actual_parameter_call_machine; apply entry_bind_machine_safe.
 - apply bind_call_parameters_exists in Arity as[bs Bound]. exists bs,before; split; [exact Bound|reflexivity].
 - intros bs entry[Bound Eq]; subst entry; exact(Safe bs Bound).
Qed.
Theorem actual_parameter_call_rejects_arity impl rho formals body expression fn values before :
 length formals<>length values ->
 ~machine_call_safe(actual_parameter_call_machine impl rho formals body expression)fn values before.
Proof.
 intros Arity Safe.
 destruct(Safe 0 _ (CP_zero _ _))as[[value[after Returned]]|[_[next Step]]]; [discriminate|].
 inversion Step; subst. match goal with H:call_parameters_prepare _ _ _ _ _ _ |- _ =>
 destruct H as[Bound _]; apply Arity,bind_call_parameters_exists; eexists; exact Bound end.
Qed.
Theorem verify_actual_parameter_call_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker demand declaration_checker impl rho before logical fn formals values :
 bind_call_parameters formals values=Some bs ->
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(read_formula_vars require) ->below n(read_formula_vars post) ->finite_world before ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho (map parameter_value bs))before(abstract_parameter_contract bs 0 require)logical ->subperm logical(wperm before) ->
 verify_parameter_function fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 require body expression post n checker=true ->
 machine_call_safe(actual_parameter_call_machine impl rho formals body expression)fn values before /\
 forall value after,machine_returns(actual_parameter_call_machine impl rho formals body expression)fn values before value after ->
 finite_world after /\wenv after=wenv before /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho
 (value::values)after post owned.
Proof.
 intros Bound Interfaces Checker Resources BodyVars Expr Bindings Env Require Post Fin Pre Sub Accepted.
 assert(below n(parameter_vars bs))as Params.
 { rewrite(@bind_call_parameters_variables formals values bs Bound); intros z Member; contradiction. }
 destruct(@verify_parameter_function_machine_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs require body expression post n checker demand declaration_checker impl rho before logical fn values
 Interfaces Checker Resources Params BodyVars Expr Bindings Env Require Post Fin Pre Sub Accepted)as[Safe Results].
 split.
 - apply actual_parameter_call_safe.
   + apply bind_call_parameters_exists; exists bs; exact Bound.
   + intros bs' Bound'; assert(bs'=bs)by congruence; subst; exact Safe.
 - intros value after Returned; apply actual_parameter_call_returns_iff in Returned as(bs' & entry & addresses & middle & Bound' & Run & Body & Return).
   assert(bs'=bs)by congruence; subst bs'.
   assert(machine_returns(parameter_returning_machine impl rho bs body expression)fn values before value after)as Actual.
   { apply parameter_returning_machine_returns_iff; exists entry,addresses,middle; auto. }
   pose proof(Results value after Actual)as Postcondition.
   rewrite(@bind_call_parameters_denote formals values bs rho Bound)in Postcondition; exact Postcondition.
Qed.
