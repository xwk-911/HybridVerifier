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
From HybridQCP Require Import TaggedReturningBody CPSProgramContractReady TreeContractReady ContractTreeInterface CPSTreeContractReady.
From HybridQCP Require Import ReturnSupportedPost.
From HybridQCP Require Import SupportedTreeExec SupportedTreeInterface SupportedTreeReady SupportedProgramReady.
From HybridQCP Require Import RestrictedWorldSteps ProjectedCallRelation.
From HybridQCP Require Import SupportedFunctionBody RestrictedTreeCPS RelatedReturnSeparation.
From HybridQCP Require Import RestrictedTreeSimulation.
From HybridQCP Require Import SupportedReturnWitness.
From HybridQCP Require Import SupportedFunctionWitness SourceObservationWitness.
From HybridQCP Require Import CheckedSupportedTreeInterface CheckedSupportedProgram.
From HybridQCP Require Import CheckedSupportedFunctionBody CheckedFunctionWitness.
Theorem checked_function_body_observation_witness call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->finite_world full ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->tagged_tree_runs impl rho full body middle ->
 return_cleanup_executes rho middle expression slots saved value after ->
 exists small_middle small_after owned reads,
 tagged_tree_runs(frame_projected_returns frame impl)rho small body small_middle /\
 return_cleanup_executes rho small_middle expression slots saved value small_after /\
 frame_restricted_world frame small_after after /\subperm owned(wperm small_after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm small_after))rho(value::terms_denote rho args)small_after post owned /\
 source_value_trace(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm small_after))rho(value::terms_denote rho args)after post owned reads /\
 Forall(wperm small_after)reads.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return.
 destruct(@checked_function_body_witness call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after
 Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return)
 as(small_middle & small_after & owned & SmallBody & SmallReturn & AfterRel & Sub & Meaning).
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct(@supported_post_observation_witness post(recursive_read_predicates canonical table nl)nl demand rho(value::terms_denote rho args)small_after after owned frame
 (@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))(source_checked_supported_demand Base)AfterRel Meaning)as[reads[Trace Owned]].
 exists small_middle,small_after,owned,reads; split; [exact SmallBody|].
 split; [exact SmallReturn|]. split; [exact AfterRel|]. split; [exact Sub|].
 split; [exact Meaning|]. split; assumption.
Qed.

Theorem checked_function_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after target :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->finite_world full ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->tagged_tree_runs impl rho full body middle ->
 return_cleanup_executes rho middle expression slots saved value after ->
 frame_restricted_world frame target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return Target.
 destruct(@checked_function_body_witness call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after
 Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return)
 as(small_middle & small_after & owned & SmallBody & SmallReturn & AfterRel & Sub & Meaning).
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 exists owned; eapply supported_post_retargets;
 [exact(@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))|exact(source_checked_supported_demand Base)|exact AfterRel|exact Target|exact Sub|exact Meaning].
Qed.

From HybridQCP Require Import NestedProjectedPost.
Theorem checked_function_nested_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after target outer :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->finite_world full ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->tagged_tree_runs impl rho full body middle ->
 return_cleanup_executes rho middle expression slots saved value after ->
 subperm outer frame ->frame_restricted_world outer target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return Include Target.
 destruct(@checked_function_body_witness call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after
 Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return)
 as(small_middle & small_after & owned & SmallBody & SmallReturn & AfterRel & Sub & Meaning).
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 exists owned; eapply supported_post_nested_projection;
 [exact(@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))|exact(source_checked_supported_demand Base)|exact Include|exact AfterRel|exact Target|exact Sub|exact Meaning].
Qed.
