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
From HybridQCP Require Import RecursiveFunctionReturns.
From HybridQCP Require Import RecursiveSourceMachine.
Fixpoint recursive_stack_result rho functions stack control result final :Prop :=match stack with
 |[]=>control=RC_value result final
 |frame::rest=>match frame,control with
  |RF_tree_next p,RC_tree_done w=>exists after,tagged_tree_runs(recursive_function_returns rho functions)rho w p after /\recursive_stack_result rho functions rest(RC_tree_done after)result final
  |RF_program_next p,RC_program_done w=>exists after,program_runs(recursive_function_returns rho functions)rho w p after /\recursive_stack_result rho functions rest(RC_program_done after)result final
  |RF_program_tree,RC_program_done w=>recursive_stack_result rho functions rest(RC_tree_done w)result final
  |RF_local_leave a T saved,RC_tree_done w=>exists after,concrete_leave w a T saved after /\recursive_stack_result rho functions rest(RC_tree_done after)result final
  |RF_function_return expression slots saved,RC_tree_done w=>exists value after,return_cleanup_executes rho w expression(literal_cleanup_slots slots)saved value after /\recursive_stack_result rho functions rest(RC_value value after)result final
  |RF_call_write a T,RC_value value w=>exists after,concrete_write w a T value after /\recursive_stack_result rho functions rest(RC_program_done after)result final
  |_,_=>False end end.
Definition recursive_configuration_result rho functions(c:recursive_configuration)result final :=let '(control,stack):=c in match control with
 |RC_dispatch fn args w=>exists value after,recursive_function_returns rho functions fn args w value after /\recursive_stack_result rho functions stack(RC_value value after)result final
 |RC_tree p w=>exists after,tagged_tree_runs(recursive_function_returns rho functions)rho w p after /\recursive_stack_result rho functions stack(RC_tree_done after)result final
 |RC_program p w=>exists after,program_runs(recursive_function_returns rho functions)rho w p after /\recursive_stack_result rho functions stack(RC_program_done after)result final
 |_=>recursive_stack_result rho functions stack control result final end.
Theorem recursive_step_result_back rho functions initial next :recursive_step rho functions initial next ->
 forall result final,recursive_configuration_result rho functions next result final ->recursive_configuration_result rho functions initial result final.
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
Theorem recursive_prefix_result_back rho functions n initial reached :
 call_prefix(recursive_source_machine rho functions)n initial reached ->forall result final,
 recursive_configuration_result rho functions reached result final ->recursive_configuration_result rho functions initial result final.
Proof.
 intro Prefix; induction Prefix; intros result final Finish; [exact Finish|].
 eapply(@recursive_step_result_back rho functions c next); [exact H0|apply IHPrefix; exact Finish].
Qed.
Theorem recursive_machine_returns_sound rho functions fn args before value after :
 machine_returns(recursive_source_machine rho functions)fn args before value after ->
 recursive_function_returns rho functions fn args before value after.
Proof.
 intros(n & reached & Prefix & Returned); apply recursive_outcome_shape in Returned; subst reached.
 assert(recursive_configuration_result rho functions(call_initial(recursive_source_machine rho functions)fn args before)value after)as Result.
 { eapply recursive_prefix_result_back; [exact Prefix|reflexivity]. }
 destruct Result as[v[w[Run Eq]]]; inversion Eq; subst; exact Run.
Qed.
