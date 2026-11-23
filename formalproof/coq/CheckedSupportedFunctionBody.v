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
From HybridQCP Require Import ProjectedCallRelation CheckedSupportedTreeExec CheckedSupportedTreeInterface CheckedSupportedTreeReady CheckedSupportedProgram.
Definition exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log :=
 exec_checked_supported_tree demand fuel canonical table nl cert check wu cu du lu specs code config s body n log
 (fun next out ll=>return_supported_post_cps demand fuel canonical check table nl cert lu code loc bindings slots out expression args post next ll).
Lemma exec_checked_supported_function_body_keeps demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log :
 forall v,In v log ->In v(snd(exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log)).
Proof.
 intros v Member; apply exec_checked_supported_tree_keeps_log; [|exact Member].
 intros next out ll u InLog; apply return_supported_post_keeps,InLog.
Qed.
Section ContractReturnBody.
Variable frame:permission.
Variable call_pre:nat->list nat->world->Prop.
Let prepared pred nl specs impl body :=tree_contract_source_ready pred nl specs call_pre impl body.
Theorem exec_checked_supported_function_body_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final demand checker impl rho w saved :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 prepared(recursive_read_predicates canonical table nl)nl specs(frame_projected_returns frame impl)body rho w /\
 forall middle,tagged_tree_runs(frame_projected_returns frame impl)rho w body middle ->
 (exists value after,return_cleanup_executes rho middle expression slots saved value after) /\
 forall value after,return_cleanup_executes rho middle expression slots saved value after ->
 finite_world after /\wenv after=saved /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after)) rho(value::terms_denote rho args)after post owned.
Proof.
 intros Interfaces Resources Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct(@exec_checked_cached_tree_entry_sound frame fuel canonical table call_pre body nl impl cert check wu cu du lu specs code config s w rho n log
 (fun next out ll=>return_supported_post_cps demand fuel canonical check table nl cert lu code loc bindings slots out expression args post next ll)
 final demand checker Interfaces Resources Model Wf Bound BodyVars Fin
 ltac:(intros next out ll v Member; apply return_supported_post_keeps,Member)Run Valid)as[Safe All].
 split; [exact Safe|]. intros middle Actual.
 destruct(All middle Actual)as(rho1 & next & out & ll & lf & Agree & Le & Model1 & Wf1 & Bound1 & Checked & Vl & Vf).
 assert(env_matches rho1 bindings saved)as Saved by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]).
 destruct(@return_supported_post_sound demand fuel canonical check table nl cert lu code loc bindings slots out expression args post next ll lf rho1 middle saved
 (source_checked_supported_canonical Base)(source_checked_supported_solver Base)
 (@recursive_read_predicates_local canonical table nl(source_checked_supported_nl_local Base))
 (tagged_checked_supported_tree_leave_sound Interfaces)(tagged_checked_supported_tree_leave_scoped Interfaces)Model1 Wf1 Bound1
 (@below_mono n next _ Le Expr)(@below_mono n next _ Le Slots)(@below_mono n next _ Le Bindings)Saved
 (@below_mono n next _ Le Args)(@below_mono n next _ Le Post)Checked Vf)
 as(value & after & owned & Returned & Restored & Sub & Meaning).
 assert(return_cleanup_executes rho middle expression slots saved value after)as Returned0.
 { eapply return_cleanup_agree; [|exact Returned]. intros z Member; symmetry.
   apply(bounded_agreement(n:=n) (xs:=cexpr_vars expression++cleanup_slot_vars slots));
   [apply below_app; split; assumption|exact Agree|exact Member]. }
 split; [exists value,after; exact Returned0|].
 intros value1 after1 Return1; destruct(return_cleanup_deterministic Returned0 Return1)as[Values Worlds]; subst value1 after1.
 split.
 - eapply parameters_cleanup_finite; [exact(proj2 Returned0)|].
   eapply tagged_tree_finite; [exact(tagged_checked_supported_tree_finite_calls Interfaces)|exact Actual|exact Fin].
 - split; [exact Restored|]. exists owned; split; [exact Sub|].
   rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
   apply(@read_source_agree post(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after)) rho rho1(value::terms_denote rho args)after owned(bounded_agreement Post Agree)),Meaning.
Qed.

End ContractReturnBody.
