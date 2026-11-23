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
From HybridQCP Require Import ActualParameterCall.
From HybridQCP Require Import TaggedTreePrefixMachine.
Record source_function_code := SourceFunctionCode {
 function_formals:list(nat*nat);
 function_body:tagged_statement;
 function_return:cexpr;
 function_require:read_formula;
 function_ensure:read_formula
}.
Definition function_code_machine impl rho f :=actual_parameter_call_machine impl rho
 (function_formals f)(function_body f)(function_return f).
Definition function_dispatch_prepare (table:nat->option source_function_code)fn (_:list nat)(before:world)f entry :=
 table fn=Some f /\entry=before.
Definition dispatched_function_machine impl rho table :=
 @entry_bind_machine source_function_code
 (((nat*list nat)*world + list parameter_binding *
   ((nat*list nat)*world + (list nat*cenv)*(tree_configuration impl + (nat*world))))%type)
 (function_dispatch_prepare table)
 (fun f=>call_initial(function_code_machine impl rho f))
 (fun f=>call_transition(function_code_machine impl rho f))
 (fun f=>call_outcome(function_code_machine impl rho f)).
Theorem dispatched_function_returns_iff impl rho table fn args before value after :
 machine_returns(dispatched_function_machine impl rho table)fn args before value after <->
 exists f,table fn=Some f /\machine_returns(function_code_machine impl rho f)fn args before value after.
Proof.
 unfold dispatched_function_machine; rewrite entry_bind_returns_iff.
 split.
 - intros(f & entry & [Found Eq] & Returned); subst entry; exists f; split; assumption.
 - intros[f[Found Returned]]; exists f,before; split; [split; [exact Found|reflexivity]|exact Returned].
Qed.
Theorem dispatched_function_safe impl rho table fn args before f :table fn=Some f ->
 machine_call_safe(function_code_machine impl rho f)fn args before ->
 machine_call_safe(dispatched_function_machine impl rho table)fn args before.
Proof.
 intros Found Safe; unfold dispatched_function_machine; apply entry_bind_machine_safe.
 - exists f,before; split; [exact Found|reflexivity].
 - intros f' entry[Found' Eq]; assert(f'=f)by congruence; subst f' entry; exact Safe.
Qed.
Theorem unknown_function_unsafe impl rho table fn args before :table fn=None ->
 ~machine_call_safe(dispatched_function_machine impl rho table)fn args before.
Proof.
 intros Unknown Safe; destruct(Safe 0 _ (CP_zero _ _))as[[value[after Returned]]|[_[next Step]]]; [discriminate|].
 inversion Step; subst. match goal with H:function_dispatch_prepare _ _ _ _ _ _ |- _ =>destruct H as[Found _]; congruence end.
Qed.
Theorem dispatched_function_execution_iff impl rho table fn args before value after :
 machine_returns(dispatched_function_machine impl rho table)fn args before value after <->
 exists f bs entry addresses middle,table fn=Some f /\bind_call_parameters(function_formals f)args=Some bs /\
 parameters_run rho before bs entry addresses /\tagged_tree_runs(machine_returns impl)rho entry(function_body f)middle /\
 return_cleanup_executes rho middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after.
Proof.
 rewrite dispatched_function_returns_iff; split.
 - intros[f[Found Returned]]; apply actual_parameter_call_returns_iff in Returned as(bs & entry & addresses & middle & Bound & Run & Body & Return).
   exists f,bs,entry,addresses,middle; auto.
 - intros(f & bs & entry & addresses & middle & Found & Bound & Run & Body & Return).
   exists f; split; [exact Found|]. apply actual_parameter_call_returns_iff; exists bs,entry,addresses,middle; auto.
Qed.
Theorem verify_dispatched_function_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs f n checker demand declaration_checker impl rho before logical fn functions values :
 functions fn=Some f ->
 bind_call_parameters (function_formals f) values=Some bs ->
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand declaration_checker ->
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config (function_body f) ->
 below n(tagged_tree_vars specs (function_body f)) ->below n(cexpr_vars (function_return f)) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings(wenv before) ->
 below n(read_formula_vars (function_require f)) ->below n(read_formula_vars (function_ensure f)) ->finite_world before ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho (map parameter_value bs))before(abstract_parameter_contract bs 0 (function_require f))logical ->subperm logical(wperm before) ->
 verify_parameter_function fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 (function_require f) (function_body f) (function_return f) (function_ensure f) n checker=true ->
 machine_call_safe(dispatched_function_machine impl rho functions)fn values before /\
 forall value after,machine_returns(dispatched_function_machine impl rho functions)fn values before value after ->
 finite_world after /\wenv after=wenv before /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho
 (value::values)after (function_ensure f) owned.
Proof.
 intros Found Bound Interfaces Checker Resources BodyVars Expr Bindings Env Require Post Fin Pre Sub Accepted.
 destruct(@verify_actual_parameter_call_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings bs
 (function_require f)(function_body f)(function_return f)(function_ensure f)n checker demand declaration_checker impl rho before logical fn(function_formals f)values
 Bound Interfaces Checker Resources BodyVars Expr Bindings Env Require Post Fin Pre Sub Accepted)as[Safe Results].
 split.
 - eapply dispatched_function_safe; [exact Found|exact Safe].
 - intros value after Returned; apply dispatched_function_returns_iff in Returned as[f'[Found' Returned]].
   assert(f'=f)by congruence; subst f'. exact(Results value after Returned).
Qed.
