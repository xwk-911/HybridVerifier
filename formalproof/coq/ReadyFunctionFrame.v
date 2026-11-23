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
From HybridQCP Require Import TaggedSourcePartialEffects TaggedSourceTreeEffects TaggedSourceTreeAnalysis
 TaggedSourceTreeFootprints HybridEffects EffectAnalysis PartitionedSourcePartialContract.
From HybridQCP Require Import ParameterReturnFrame ContractReturningEntry.
From HybridQCP Require Import TreeContractReady ReadyCallEffects.
Theorem ready_function_body_frame pred nl specs impl pre rho entry body middle frame :
 call_pre_protects pre specs impl ->
 tagged_tree_runs impl rho entry body middle ->tree_contract_ready pre impl rho entry body ->tagged_tree_calls_ready pred nl specs impl rho entry body ->
 subperm frame(wperm entry) ->tagged_tree_footprint_protected pred nl specs rho(wenv entry)body frame ->
 (forall a,frame a ->~may_write(tagged_tree_write_hints body)(wenv entry)a) ->
 memory_agrees frame(wmem entry)(wmem middle) /\subperm frame(wperm middle).
Proof.
 intros Contracts Run Safe Ready Sub Calls Writes.
 destruct(@actual_ready_tree_effects pred nl specs impl pre rho entry body middle Contracts Run Safe Ready)as[events Effects].
 pose proof(proj1(tagged_tree_effects_preserve Effects))as Trace.
 assert(forall a,frame a ->wperm middle a /\wmem entry a=wmem middle a)as Preserve.
 { intros a Own. destruct(@tagged_tree_writes_preserve pred nl specs impl rho entry body middle events a Effects
   (Calls a Own)(@tagged_syntactic_writes_protect body(wenv entry)a(Writes a Own))(Sub a Own))as[Protected Live].
   exact(traced_memory Trace(Sub a Own)Protected). }
 split; intros a Own; [exact(proj2(Preserve a Own))|exact(proj1(Preserve a Own))].
Qed.
Theorem ready_parameter_function_frame pred nl specs impl pre rho before bs entry addresses body middle expression value after frame :
 call_pre_protects pre specs impl ->
 parameters_run rho before bs entry addresses ->subperm frame(wperm before) ->
 tagged_tree_runs impl rho entry body middle ->tree_contract_ready pre impl rho entry body ->tagged_tree_calls_ready pred nl specs impl rho entry body ->
 tagged_tree_footprint_protected pred nl specs rho(wenv entry)body frame ->
 (forall a,frame a ->~may_write(tagged_tree_write_hints body)(wenv entry)a) ->
 return_cleanup_executes rho middle expression(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 protected_call_effect before frame after.
Proof.
 intros Contracts Params Caller Run Safe Ready Calls Writes Return.
 assert(subperm frame(wperm entry))as EntrySub.
 { intros a Own; apply(parameters_permissions Params a); left; exact(Caller a Own). }
 destruct(@ready_function_body_frame pred nl specs impl pre rho entry body middle frame Contracts Run Safe Ready EntrySub Calls Writes)as[Memory Permission].
 eapply parameter_return_protected_effect; eassumption.
Qed.
