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
From HybridQCP Require Import RecursiveFunctionReturns.
From HybridQCP Require Import RecursiveSourceMachine.
From HybridQCP Require Import RecursiveSourceMachineSoundness.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness.
Definition open_reaches rho functions external_names E initial reached :=exists n,
 call_prefix(open_recursive_machine rho functions external_names E)n initial reached.
Definition open_internal_reaches rho functions external_names E initial reached :=
 open_reaches rho functions external_names E(OR_internal initial)(OR_internal reached).
Lemma open_reaches_trans rho functions external_names E a b c :
 open_reaches rho functions external_names E a b ->open_reaches rho functions external_names E b c ->
 open_reaches rho functions external_names E a c.
Proof. intros[n A][m B]; exists(n+m); eapply call_prefix_compose; eassumption. Qed.
Lemma open_internal_step_reaches rho functions external_names E initial next :recursive_step rho functions initial next ->
 open_internal_reaches rho functions external_names E initial next.
Proof.
 intro Step; exists 1; econstructor; [cbn; eapply recursive_step_pending; exact Step|apply ORS_internal; exact Step|constructor].
Qed.
Lemma open_internal_reaches_trans rho functions external_names E a b c :
 open_internal_reaches rho functions external_names E a b ->open_internal_reaches rho functions external_names E b c ->
 open_internal_reaches rho functions external_names E a c.
Proof. apply open_reaches_trans. Qed.
Lemma open_external_prefix_lift rho functions external_names E n current reached :call_prefix E n current reached ->
 forall fn args before stack,call_prefix(open_recursive_machine rho functions external_names E)n
 (OR_external fn args before current stack)(OR_external fn args before reached stack).
Proof.
 intro Prefix; induction Prefix; intros fn args before stack; [constructor|].
 econstructor; [reflexivity|apply ORS_external; eassumption|apply IHPrefix].
Qed.
Lemma open_external_return_reaches rho functions external_names E fn args before value after :
 functions fn=None ->external_names fn ->machine_returns E fn args before value after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_dispatch fn args before,stack)(RC_value value after,stack).
Proof.
 intros Unknown Declared(n & reached & Prefix & Done)stack; unfold open_internal_reaches.
 eapply open_reaches_trans.
 - exists 1; econstructor; [reflexivity|apply ORS_enter; assumption|constructor].
 - eapply open_reaches_trans.
   + exists n; apply open_external_prefix_lift,Prefix.
   + exists 1; econstructor; [reflexivity|apply ORS_return; exact Done|constructor].
Qed.
Theorem program_runs_open_reaches rho functions external_names E impl :
 (forall fn args before value after,impl fn args before value after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_dispatch fn args before,stack)(RC_value value after,stack)) ->
 forall before p after,program_runs impl rho before p after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_program p before,stack)(RC_program_done after,stack).
Proof.
 intros Calls before p after Run; induction Run; intro stack.
 - apply open_internal_step_reaches,RS_skip.
 - apply open_internal_step_reaches,RS_assign; exact H.
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_call; eassumption|].
   eapply open_internal_reaches_trans; [apply Calls; exact H1|].
   apply open_internal_step_reaches,RS_call_write; exact H2.
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_program_sequence|].
   eapply open_internal_reaches_trans; [apply IHRun1|].
   eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_program_next|apply IHRun2].
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_program_true; eassumption|apply IHRun].
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_program_false; eassumption|apply IHRun].
Qed.
Theorem tree_runs_open_reaches rho functions external_names E impl :
 (forall fn args before value after,impl fn args before value after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_dispatch fn args before,stack)(RC_value value after,stack)) ->
 forall before p after,tagged_tree_runs impl rho before p after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_tree p before,stack)(RC_tree_done after,stack).
Proof.
 intros Calls before p after Run; induction Run; intro stack.
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_tree_program|].
   eapply open_internal_reaches_trans; [eapply program_runs_open_reaches; [exact Calls|exact H]|].
   apply open_internal_step_reaches,RS_program_tree.
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_tree_sequence|].
   eapply open_internal_reaches_trans; [apply IHRun1|].
   eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_tree_next|apply IHRun2].
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_tree_true; eassumption|apply IHRun].
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_tree_false; eassumption|apply IHRun].
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_local; eassumption|].
   eapply open_internal_reaches_trans; [apply IHRun|].
   apply open_internal_step_reaches; eapply RS_local_leave; eassumption.
 - apply open_internal_step_reaches; eapply RS_while_false; eassumption.
 - eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_while_true; eassumption|].
   eapply open_internal_reaches_trans; [apply IHRun1|].
   eapply open_internal_reaches_trans; [apply open_internal_step_reaches,RS_tree_next|apply IHRun2].
 - apply open_internal_step_reaches,RS_rewrite.
Qed.
Theorem open_recursive_returns_reaches rho functions external_names E fn args before value after :
 open_recursive_returns rho functions external_names E fn args before value after ->forall stack,
 open_internal_reaches rho functions external_names E(RC_dispatch fn args before,stack)(RC_value value after,stack).
Proof.
 revert fn args before value after.
 apply(@open_recursive_returns_least rho functions external_names E(fun fn args before value after=>forall stack,
 open_internal_reaches rho functions external_names E(RC_dispatch fn args before,stack)(RC_value value after,stack))).
 - intros fn args before value after f bs entry addresses middle Found Bound Params Body Return stack.
   eapply open_internal_reaches_trans; [apply open_internal_step_reaches; eapply RS_dispatch; eassumption|].
   eapply open_internal_reaches_trans.
   + eapply tree_runs_open_reaches; [|exact Body]. intros fn' args' w v after' Call; exact Call.
   + apply open_internal_step_reaches; apply RS_function_return; exact Return.
 - intros fn args before value after Unknown Declared Returned; eapply open_external_return_reaches; eassumption.
Qed.
Theorem open_recursive_machine_returns_complete rho functions external_names E fn args before value after :
 open_recursive_returns rho functions external_names E fn args before value after ->
 machine_returns(open_recursive_machine rho functions external_names E)fn args before value after.
Proof.
 intro Run; destruct(open_recursive_returns_reaches rho functions external_names E fn args before value after Run [])as[n Prefix].
 exists n,(OR_internal(RC_value value after,[])); split; [exact Prefix|reflexivity].
Qed.
Theorem open_recursive_machine_returns_iff rho functions external_names E fn args before value after :
 machine_returns(open_recursive_machine rho functions external_names E)fn args before value after <->
 open_recursive_returns rho functions external_names E fn args before value after.
Proof. split; [apply open_recursive_machine_returns_sound|apply open_recursive_machine_returns_complete]. Qed.
