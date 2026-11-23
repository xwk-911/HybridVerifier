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
Unset Implicit Arguments.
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
From HybridQCP Require Import RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallPrefixSafety.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine.
Fixpoint open_recursive_stack_result rho functions external_names E stack control result final :Prop :=match stack with
 |[]=>control=RC_value result final
 |frame::rest=>match frame,control with
  |RF_tree_next p,RC_tree_done w=>exists after,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w p after /\open_recursive_stack_result rho functions external_names E rest(RC_tree_done after)result final
  |RF_program_next p,RC_program_done w=>exists after,program_runs(open_recursive_returns rho functions external_names E)rho w p after /\open_recursive_stack_result rho functions external_names E rest(RC_program_done after)result final
  |RF_program_tree,RC_program_done w=>open_recursive_stack_result rho functions external_names E rest(RC_tree_done w)result final
  |RF_local_leave a T saved,RC_tree_done w=>exists after,concrete_leave w a T saved after /\open_recursive_stack_result rho functions external_names E rest(RC_tree_done after)result final
  |RF_function_return expression slots saved,RC_tree_done w=>exists value after,return_cleanup_executes rho w expression(literal_cleanup_slots slots)saved value after /\open_recursive_stack_result rho functions external_names E rest(RC_value value after)result final
  |RF_call_write a T,RC_value value w=>exists after,concrete_write w a T value after /\open_recursive_stack_result rho functions external_names E rest(RC_program_done after)result final
  |_,_=>False end end.
Definition open_internal_configuration_result rho functions external_names E(c:recursive_configuration)result final :=let '(control,stack):=c in match control with
 |RC_dispatch fn args w=>exists value after,open_recursive_returns rho functions external_names E fn args w value after /\open_recursive_stack_result rho functions external_names E stack(RC_value value after)result final
 |RC_tree p w=>exists after,tagged_tree_runs(open_recursive_returns rho functions external_names E)rho w p after /\open_recursive_stack_result rho functions external_names E stack(RC_tree_done after)result final
 |RC_program p w=>exists after,program_runs(open_recursive_returns rho functions external_names E)rho w p after /\open_recursive_stack_result rho functions external_names E stack(RC_program_done after)result final
 |_=>open_recursive_stack_result rho functions external_names E stack control result final end.
Theorem open_internal_step_result_back rho functions external_names E initial next :recursive_step rho functions initial next ->
 forall result final,open_internal_configuration_result rho functions external_names E next result final ->open_internal_configuration_result rho functions external_names E initial result final.
Proof.
 intro Step; destruct Step; intros result final Finish; cbn in Finish|-*.
 - destruct Finish as[middle[Body[value[after[Return Rest]]]]]. exists value,after; split; [|exact Rest].
   econstructor; eassumption.
 - destruct Finish as[after[Run Rest]]; exists after; split; [apply TR_program; exact Run|exact Rest].
 - destruct Finish as[middle[A[after[B Rest]]]]; exists after; split; [eapply TR_sequence; eassumption|exact Rest].
 - destruct Finish as[after[Run Rest]]; exists after; split; [eapply TR_true; eassumption|exact Rest].
 - destruct Finish as[after[Run Rest]]; exists after; split; [eapply TR_false; eassumption|exact Rest].
 - destruct Finish as[middle[Body[after[Leave Rest]]]]; exists after; split; [eapply TR_local; eassumption|exact Rest].
 - destruct Finish as[middle[Body[after[Tail Rest]]]]; exists after; split; [eapply TR_while_true; eassumption|exact Rest].
 - exists w; split; [apply TR_while_false; exact H|exact Finish].
 - exists w; split; [apply TR_rewrite|exact Finish].
 - exists w; split; [apply PR_skip|exact Finish].
 - exists after; split; [apply PR_assign; exact H|exact Finish].
 - destruct Finish as[value[middle[Call[after[Write Rest]]]]]; exists after; split; [eapply PR_call; eassumption|exact Rest].
 - destruct Finish as[middle[A[after[B Rest]]]]; exists after; split; [eapply PR_seq; eassumption|exact Rest].
 - destruct Finish as[after[Run Rest]]; exists after; split; [eapply PR_if_true; eassumption|exact Rest].
 - destruct Finish as[after[Run Rest]]; exists after; split; [eapply PR_if_false; eassumption|exact Rest].
 - exact Finish.
 - exact Finish.
 - exact Finish.
 - exists after; split; assumption.
 - exists value,after; split; assumption.
 - exists after; split; assumption.
Qed.
Definition open_recursive_configuration_result rho functions external_names E(c:open_recursive_configuration E)result final :=match c with
 |OR_internal c=>open_internal_configuration_result rho functions external_names E c result final
 |OR_external fn args before current stack=>
   exists count reached value after,call_prefix E count current reached /\call_outcome E reached=Some(value,after) /\
    open_recursive_stack_result rho functions external_names E stack(RC_value value after)result final
 end.
Theorem open_recursive_step_result_back rho functions external_names E initial next :
 open_recursive_step rho functions external_names E initial next ->forall result final,
 open_recursive_configuration_result rho functions external_names E next result final ->
 open_recursive_configuration_result rho functions external_names E initial result final.
Proof.
 intro Step; destruct Step; intros result final Finish; cbn in Finish|-*.
 - eapply open_internal_step_result_back; eassumption.
 - destruct Finish as(count & reached & value & after & Prefix & Done & Rest).
   exists value,after; split; [|exact Rest]. eapply Open_external_return; [exact H|exact H0|].
   exists count,reached; auto.
 - destruct Finish as(count & reached & value & after & Prefix & Done & Rest).
   exists(S count),reached,value,after; split; [econstructor; eassumption|auto].
 - exists 0,current,value,after; split; [constructor|auto].
Qed.
Theorem open_recursive_prefix_result_back rho functions external_names E n initial reached :
 call_prefix(open_recursive_machine rho functions external_names E)n initial reached ->forall result final,
 open_recursive_configuration_result rho functions external_names E reached result final ->
 open_recursive_configuration_result rho functions external_names E initial result final.
Proof.
 intro Prefix; induction Prefix; intros result final Finish; [exact Finish|].
 eapply open_recursive_step_result_back; [exact H0|apply IHPrefix; exact Finish].
Qed.
Theorem open_recursive_machine_returns_sound rho functions external_names E fn args before value after :
 machine_returns(open_recursive_machine rho functions external_names E)fn args before value after ->
 open_recursive_returns rho functions external_names E fn args before value after.
Proof.
 intros(n & reached & Prefix & Returned); apply open_recursive_outcome_shape in Returned; subst reached.
 assert(open_recursive_configuration_result rho functions external_names E
   (call_initial(open_recursive_machine rho functions external_names E)fn args before)value after)as Result.
 { eapply open_recursive_prefix_result_back; [exact Prefix|reflexivity]. }
 destruct Result as(v & w & Run & Equal); inversion Equal; subst; exact Run.
Qed.
