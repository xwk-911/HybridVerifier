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
From HybridQCP Require Import RecursiveSourceMachineCompleteness.
From HybridQCP Require Import LoopPrefixes.
Theorem recursive_returns_environment rho functions fn args before value after :
 recursive_function_returns rho functions fn args before value after ->wenv after=wenv before.
Proof.
 intro Run; destruct Run as[fn args before value after f bs entry addresses middle Found Bound Params Body Return].
 destruct Return as[Eval Cleanup]; eapply parameters_cleanup_environment; exact Cleanup.
Qed.
Theorem recursive_calls_finite rho functions :functions_preserve_finiteness(machine_returns(recursive_source_machine rho functions)).
Proof. intros fn args before value after Fin Run; eapply recursive_machine_returns_finite; eassumption. Qed.
Theorem recursive_calls_environment rho functions :calls_preserve_environment(machine_returns(recursive_source_machine rho functions)).
Proof. intros fn args before value after Run; apply recursive_machine_returns_sound in Run; eapply recursive_returns_environment; exact Run. Qed.
Theorem recursive_program_runs_iff rho functions before p after :
 program_runs(machine_returns(recursive_source_machine rho functions))rho before p after <->
 program_runs(recursive_function_returns rho functions)rho before p after.
Proof.
 split; eapply program_runs_call_map; intros fn args w value result Run; apply recursive_machine_returns_iff; exact Run.
Qed.
Theorem recursive_tree_runs_iff rho functions before p after :
 tagged_tree_runs(machine_returns(recursive_source_machine rho functions))rho before p after <->
 tagged_tree_runs(recursive_function_returns rho functions)rho before p after.
Proof.
 split; eapply tagged_tree_runs_call_map; intros fn args w value result Run; apply recursive_machine_returns_iff; exact Run.
Qed.
Theorem recursive_dispatch_returns_fixed rho functions fn args before value after :
 machine_returns(dispatched_function_machine(recursive_source_machine rho functions)rho functions)fn args before value after <->
 machine_returns(recursive_source_machine rho functions)fn args before value after.
Proof.
 rewrite dispatched_function_execution_iff,recursive_machine_returns_iff,recursive_function_returns_unfold.
 setoid_rewrite recursive_tree_runs_iff; reflexivity.
Qed.
