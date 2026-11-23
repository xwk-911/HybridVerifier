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
From HybridQCP Require Import CheckedSupportedTreeInterface CheckedSupportedProgram CheckedSupportedTreeReady.
From HybridQCP Require Import CheckedSupportedFunctionBody.
Theorem checked_function_body_witness call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after :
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
 exists small_middle small_after owned,
 tagged_tree_runs(frame_projected_returns frame impl)rho small body small_middle /\
 return_cleanup_executes rho small_middle expression slots saved value small_after /\
 frame_restricted_world frame small_after after /\subperm owned(wperm small_after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm small_after))rho(value::terms_denote rho args)small_after post owned.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid Actual Return.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct(@exec_checked_cached_tree_entry_sound frame fuel canonical table call_pre body nl impl cert check wu cu du lu specs code config s small rho n log
 (fun next out ll=>return_supported_post_cps demand fuel canonical check table nl cert lu code loc bindings slots out expression args post next ll)
 final demand checker Interfaces Resources Model Wf Bound BodyVars(@restriction_finite frame small full Rel Fin)
 ltac:(intros next out ll v Member; apply return_supported_post_keeps,Member)Run Valid)as[Ready All].
 destruct(@tagged_tree_runs_projected frame impl call_pre rho Calls full body middle Actual small Rel(proj1 Ready))as[small_middle[SmallBody MiddleRel]].
 destruct(All small_middle SmallBody)as(rho1 & next & out & ll & lf & Agree & Le & Model1 & Wf1 & Bound1 & Checked & Vl & Vf).
 assert(return_cleanup_executes rho1 middle expression slots saved value after)as Return1.
 { eapply return_cleanup_agree; [|exact Return]. apply bounded_agreement with(n:=n); [apply below_app; split; assumption|exact Agree]. }
 assert(env_matches rho1 bindings saved)as Saved by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]).
 destruct(@return_supported_post_witness demand fuel canonical check table nl cert lu code loc bindings slots out expression args post next ll lf rho1 small_middle middle saved frame value after
 (source_checked_supported_canonical Base)(source_checked_supported_solver Base)(@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))
 (tagged_checked_supported_tree_leave_sound Interfaces)(tagged_checked_supported_tree_leave_scoped Interfaces)(source_checked_supported_demand Base)
 MiddleRel Model1 Wf1 Bound1(@below_mono n next _ Le Expr)(@below_mono n next _ Le Slots)(@below_mono n next _ Le Bindings)Saved
 (@below_mono n next _ Le Args)(@below_mono n next _ Le Post)Checked Vf Return1)
 as(small_after & owned & SmallReturn & AfterRel & Sub & Meaning).
 exists small_middle,small_after,owned; split; [exact SmallBody|]. split.
 - eapply return_cleanup_agree; [|exact SmallReturn]. intros z Member; symmetry.
   apply(bounded_agreement(n:=n)(xs:=cexpr_vars expression++cleanup_slot_vars slots));
   [apply below_app; split; assumption|exact Agree|exact Member].
 - split; [exact AfterRel|]. split; [exact Sub|].
   rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
   apply(@read_source_agree post(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm small_after))rho rho1(value::terms_denote rho args)small_after owned(bounded_agreement Post Agree)),Meaning.
Qed.
