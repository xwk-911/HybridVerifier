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
From HybridQCP Require Import RecursiveSourceMachineSoundness.
Definition recursive_reaches rho functions initial reached :=exists n,call_prefix(recursive_source_machine rho functions)n initial reached.
Arguments recursive_reaches rho functions initial reached : clear implicits.
Lemma recursive_reaches_refl rho functions c :recursive_reaches rho functions c c.
Proof. exists 0; constructor. Qed.
Lemma recursive_step_reaches rho functions initial next :recursive_step rho functions initial next ->recursive_reaches rho functions initial next.
Proof. intro Step; exists 1; econstructor; [exact(@recursive_step_pending rho functions initial next Step)|exact Step|constructor]. Qed.
Lemma recursive_reaches_trans rho functions a b c :recursive_reaches rho functions a b ->recursive_reaches rho functions b c ->recursive_reaches rho functions a c.
Proof. intros[n A][m B]; exists(n+m); eapply call_prefix_compose; eassumption. Qed.
Theorem program_runs_recursive_reaches rho functions impl :
 (forall fn args before value after,impl fn args before value after ->forall stack,
 recursive_reaches rho functions(RC_dispatch fn args before,stack)(RC_value value after,stack)) ->
 forall before p after,program_runs impl rho before p after ->forall stack,
 recursive_reaches rho functions(RC_program p before,stack)(RC_program_done after,stack).
Proof.
 intros Calls before p after Run; induction Run; intro stack.
 - apply recursive_step_reaches,RS_skip.
 - apply recursive_step_reaches,RS_assign; exact H.
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_call; eassumption|].
   eapply recursive_reaches_trans; [apply Calls; exact H1|].
   apply recursive_step_reaches,RS_call_write; exact H2.
 - eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_program_sequence|].
   eapply recursive_reaches_trans; [apply IHRun1|].
   eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_program_next|apply IHRun2].
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_program_true; eassumption|apply IHRun].
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_program_false; eassumption|apply IHRun].
Qed.
Theorem tree_runs_recursive_reaches rho functions impl :
 (forall fn args before value after,impl fn args before value after ->forall stack,
 recursive_reaches rho functions(RC_dispatch fn args before,stack)(RC_value value after,stack)) ->
 forall before p after,tagged_tree_runs impl rho before p after ->forall stack,
 recursive_reaches rho functions(RC_tree p before,stack)(RC_tree_done after,stack).
Proof.
 intros Calls before p after Run; induction Run; intro stack.
 - eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_tree_program|].
   eapply recursive_reaches_trans; [eapply program_runs_recursive_reaches; [exact Calls|exact H]|].
   apply recursive_step_reaches,RS_program_tree.
 - eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_tree_sequence|].
   eapply recursive_reaches_trans; [apply IHRun1|].
   eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_tree_next|apply IHRun2].
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_tree_true; eassumption|apply IHRun].
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_tree_false; eassumption|apply IHRun].
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_local; eassumption|].
   eapply recursive_reaches_trans; [apply IHRun|].
   apply recursive_step_reaches; eapply RS_local_leave; eassumption.
 - apply recursive_step_reaches; eapply RS_while_false; eassumption.
 - eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_while_true; eassumption|].
   eapply recursive_reaches_trans; [apply IHRun1|].
   eapply recursive_reaches_trans; [apply recursive_step_reaches,RS_tree_next|apply IHRun2].
 - apply recursive_step_reaches,RS_rewrite.
Qed.
Theorem recursive_returns_reaches rho functions fn args before value after :
 recursive_function_returns rho functions fn args before value after ->forall stack,
 recursive_reaches rho functions(RC_dispatch fn args before,stack)(RC_value value after,stack).
Proof.
 revert fn args before value after.
 apply(@recursive_function_returns_least rho functions(fun fn args before value after=>forall stack,
 recursive_reaches rho functions(RC_dispatch fn args before,stack)(RC_value value after,stack))).
 intros fn args before value after f bs entry addresses middle Found Bound Params Body Return stack.
 eapply recursive_reaches_trans; [apply recursive_step_reaches; eapply RS_dispatch; eassumption|].
 eapply recursive_reaches_trans.
 - eapply tree_runs_recursive_reaches; [|exact Body]. intros fn' args' w v after' Call; exact Call.
 - apply recursive_step_reaches; apply RS_function_return; exact Return.
Qed.
Theorem recursive_machine_returns_complete rho functions fn args before value after :
 recursive_function_returns rho functions fn args before value after ->
 machine_returns(recursive_source_machine rho functions)fn args before value after.
Proof.
 intro Run; destruct(recursive_returns_reaches Run [])as[n Prefix].
 exists n,(RC_value value after,[]); split; [exact Prefix|reflexivity].
Qed.
Theorem recursive_machine_returns_iff rho functions fn args before value after :
 machine_returns(recursive_source_machine rho functions)fn args before value after <->
 recursive_function_returns rho functions fn args before value after.
Proof. split; [apply recursive_machine_returns_sound|apply recursive_machine_returns_complete]. Qed.
