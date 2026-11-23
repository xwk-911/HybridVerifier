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
From HybridQCP Require Import RecursiveFunctionReturns PartitionedSourcePartialContract RecursiveSourceMachine RecursiveSourceMachineSoundness.
From HybridQCP Require Import ProjectedCallRelation RestrictedWorldSteps CheckedSupportedTemplate.
(* The induction invariant quantifies over every projection of the same actual
   return, so recursive calls may be checked under a larger removed frame. *)
Definition projected_supported_return_property pred nl demand specs :function_semantics :=
 fun fn values full value after=>forall frame small small_after,
 frame_restricted_world frame small full ->frame_restricted_world frame small_after after ->
 forall assertion_rho logical,subperm logical(wperm small) ->
 read_source_meaning pred(supported_nl nl demand(wperm small))assertion_rho values small(ps_requires(specs fn))logical ->
 exists returned,protected_call_effect small(ps_private(specs fn)values small)small_after /\
 read_source_meaning pred nl assertion_rho(value::values)small_after(ps_ensures(specs fn))returned /\
 subperm returned(wperm small_after) /\disjoint returned(ps_private(specs fn)values small).
Theorem projected_supported_contract_property pred nl demand specs impl :
 (forall frame fn,supported_source_partial_contract pred nl demand(frame_projected_returns frame impl)fn
 (ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) <->
 (forall fn values full value after,impl fn values full value after ->
 projected_supported_return_property pred nl demand specs fn values full value after).
Proof.
 split.
 - intros Contracts fn values full value after Actual frame small small_after Before After assertion_rho logical Sub Pre.
   eapply Contracts; [exact Sub|exact Pre|]. exists full,after; split; [exact Before|]. split; assumption.
 - intros All frame fn assertion_rho values small logical Sub Pre value small_after
   [full[after[Before[Actual After]]]].
   exact(All fn values full value after Actual frame small small_after Before After assertion_rho logical Sub Pre).
Qed.
Theorem recursive_projected_supported_contract_closure pred nl demand specs rho functions :
 (forall R:function_semantics,
  (forall fn args before value after,R fn args before value after ->recursive_function_returns rho functions fn args before value after) ->
  (forall frame fn,supported_source_partial_contract pred nl demand(frame_projected_returns frame R)fn
   (ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  forall fn args before value after f bs entry addresses middle,
  functions fn=Some f ->bind_call_parameters(function_formals f)args=Some bs ->parameters_run rho before bs entry addresses ->
  tagged_tree_runs R rho entry(function_body f)middle ->
  return_cleanup_executes rho middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
  projected_supported_return_property pred nl demand specs fn args before value after) ->
 forall frame fn,supported_source_partial_contract pred nl demand(frame_projected_returns frame(recursive_function_returns rho functions))fn
 (ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn)).
Proof.
 intro Closed.
 set(R:=fun fn args before value after=>recursive_function_returns rho functions fn args before value after /\
 projected_supported_return_property pred nl demand specs fn args before value after).
 assert(forall fn args before value after,recursive_function_returns rho functions fn args before value after ->R fn args before value after)as All.
 { apply recursive_function_returns_least.
   intros fn args before value after f bs entry addresses middle Found Bound Params Body Return; split.
   - eapply Recursive_function_return; [exact Found|exact Bound|exact Params| |exact Return].
     eapply tagged_tree_runs_call_map; [|exact Body]. intros fn' args' w v after' Run; exact(proj1 Run).
   - eapply(Closed R); [| |exact Found|exact Bound|exact Params|exact Body|exact Return].
     + intros fn' args' w v after' Run; exact(proj1 Run).
     + apply projected_supported_contract_property; intros fn' args' w v after' Run; exact(proj2 Run). }
 apply projected_supported_contract_property; intros fn args before value after Run; exact(proj2(All fn args before value after Run)).
Qed.
Theorem recursive_projected_supported_contract_machine pred nl demand specs rho functions :
 (forall frame fn,supported_source_partial_contract pred nl demand(frame_projected_returns frame(recursive_function_returns rho functions))fn
 (ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 forall frame fn,supported_source_partial_contract pred nl demand(frame_projected_returns frame(machine_returns(recursive_source_machine rho functions)))fn
 (ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn)).
Proof.
 intros Contracts frame fn assertion_rho values before logical Sub Pre value after[full[returned[Before[Actual After]]]].
 eapply Contracts; [exact Sub|exact Pre|]. exists full,returned; split; [exact Before|]. split; [|exact After].
 apply recursive_machine_returns_sound; exact Actual.
Qed.
