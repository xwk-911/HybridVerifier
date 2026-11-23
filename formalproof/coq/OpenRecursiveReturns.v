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
From HybridQCP Require Import SourceFunctionDispatch.
From HybridQCP Require Import RecursiveFunctionReturns CallPrefixSafety.
Inductive open_recursive_returns (rho:valuation)(functions:nat->option source_function_code)
 (external_names:nat->Prop)(external_machine:call_machine) :function_semantics :=
 | Open_internal_return fn args before value after f bs entry addresses middle :
   functions fn=Some f ->bind_call_parameters(function_formals f)args=Some bs ->
   parameters_run rho before bs entry addresses ->
   tagged_tree_runs(open_recursive_returns rho functions external_names external_machine)rho entry(function_body f)middle ->
   return_cleanup_executes rho middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
   open_recursive_returns rho functions external_names external_machine fn args before value after
 | Open_external_return fn args before value after :functions fn=None ->external_names fn ->
   machine_returns external_machine fn args before value after ->
   open_recursive_returns rho functions external_names external_machine fn args before value after.
Theorem open_recursive_returns_least rho functions external_names external_machine (R:function_semantics) :
 (forall fn args before value after f bs entry addresses middle,
 functions fn=Some f ->bind_call_parameters(function_formals f)args=Some bs ->
 parameters_run rho before bs entry addresses ->tagged_tree_runs R rho entry(function_body f)middle ->
 return_cleanup_executes rho middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 R fn args before value after) ->
 (forall fn args before value after,functions fn=None ->external_names fn ->
 machine_returns external_machine fn args before value after ->R fn args before value after) ->
 forall fn args before value after,open_recursive_returns rho functions external_names external_machine fn args before value after ->R fn args before value after.
Proof.
 intros Internal External; fix IH 6; intros fn args before value after Run.
 destruct Run as[fn args before value after f bs entry addresses middle Found Bound Params Body Return|fn args before value after Unknown Declared Return].
 - eapply Internal; [exact Found|exact Bound|exact Params| |exact Return].
   clear Found Bound Params Return; induction Body.
   + apply TR_program; induction H; eauto using IH,PR_skip,PR_assign,PR_call,PR_seq,PR_if_true,PR_if_false.
   + eapply TR_sequence; eassumption.
   + eapply TR_true; eassumption.
   + eapply TR_false; eassumption.
   + eapply TR_local; eassumption.
   + eapply TR_while_false; eassumption.
   + eapply TR_while_true; eassumption.
   + apply TR_rewrite.
 - eapply External; eassumption.
Qed.
Theorem open_recursive_returns_internal rho functions external_names external_machine fn args before value after :
 recursive_function_returns rho functions fn args before value after ->
 open_recursive_returns rho functions external_names external_machine fn args before value after.
Proof.
 revert fn args before value after; apply recursive_function_returns_least.
 intros; eapply Open_internal_return; eassumption.
Qed.
Theorem open_recursive_returns_external_iff rho functions external_names external_machine fn args before value after :
 functions fn=None ->
 (open_recursive_returns rho functions external_names external_machine fn args before value after <->
 external_names fn /\machine_returns external_machine fn args before value after).
Proof.
 intro Unknown; split.
 - intro Run; inversion Run; subst; [congruence|auto].
 - intros[Declared Run]; eapply Open_external_return; eassumption.
Qed.
