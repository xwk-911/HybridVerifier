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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import ObservedLoopCutpoints ObservedLoopEntry.

From HybridQCP Require Import DeclarationCPS FiniteExecution ObservedLoopExecutor ObservedLoopSafety ObservedSourceTree.
From HybridQCPWork Require Import SupportedObservedEffects SupportedObservedTreeEffects SupportedObservedEffectAgreement SupportedObservedLoopResources
 VerifiedObservedLoopCutpoints VerifiedObservedLoopExecutor VerifiedObservedLoopSafety.
Definition exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q :=
 check_supported_loop_resources(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select s n loc log
 (fun checked logs=>exec_observed_loop demand fuel canonical check table nl cert kb keep selected select loc run tags checked invariant guard n logs Q).
Lemma exec_certified_supported_loop_keeps demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q :
 access_tree_keeps run ->(forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q)).
Proof. intros RK Keep; apply check_supported_loop_resources_keeps; intros checked logs; apply exec_observed_loop_keeps; assumption. Qed.
Lemma supported_prefix_then_loop pred nl demand pre impl rho guard body initial count middle events loc invariant :
 supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count middle events ->forall after more,
 supported_tree_effect_run pred nl demand pre impl rho middle(TWhile loc invariant guard body)after more ->
 supported_tree_effect_run pred nl demand pre impl rho initial(TWhile loc invariant guard body)after(events++more).
Proof.
 intro Prefix; induction Prefix; intros final more Tail; [exact Tail|].
 rewrite <-app_assoc; apply IHPrefix; eapply STE_while_true; eassumption.
Qed.
Lemma supported_prefix_completes pred nl demand pre impl rho guard body initial count after events loc invariant :
 supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events ->cevaluates rho after guard 0 ->
 supported_tree_effect_run pred nl demand pre impl rho initial(TWhile loc invariant guard body)after events.
Proof.
 intros Prefix Zero; rewrite <-app_nil_r with(l:=events).
 eapply supported_prefix_then_loop; [exact Prefix|constructor; exact Zero].
Qed.
Section CertifiedLoop.
Variable fuel:nat.
Variable canonical check:symcheck.
Variable table:nat->read_predicate_declaration.
Variable nl:nl_interpretation.
Variable demand:nl_demand.
Variable checker:hybrid_vc->bool.
Hypothesis Checker:checker_sound(recursive_read_predicates canonical table nl)nl checker.
Hypothesis Canonical:symcheck_sound canonical.
Hypothesis Sound:symcheck_sound check.
Hypothesis Local:nl_footprint_local nl.
Hypothesis Demand:nl_demand_sound nl demand.
Hypothesis Accepted:forall id,verify_scoped_declaration canonical table nl demand id checker=true.
Hypothesis Coverage:forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Variable cert:precision_policy.
Variable keep:resource->bool.
Variable impl:function_semantics.
Variable pre post:nat->read_formula.
Variable body:tagged_statement.
Variable run:access_tree_executor.
Hypothesis RunKeep:access_tree_keeps run.
Hypothesis RunSound:forall rho w after tags s n log Q final owned protected,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_runs impl rho w body after ->observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after protected Q.
Hypothesis RunEffects:forall rho w after tags s n log Q final owned protected,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_runs impl rho w body after ->exists events,supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body rho w after events.
Theorem exec_certified_supported_loop_preserves rho n tags s initial owned seen protected invariant guard kb selected select loc log Q final :
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned seen ->
 subperm seen protected ->disjoint owned protected ->subperm protected(wperm initial) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n(borrowed_tree_vars pre post body) ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho guard initial count reached ->
 protected_call_effect initial protected reached /\borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected /\
 exists events,borrowed_effect_prefix(fun r w after=>tagged_tree_runs impl r w body after)
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)rho guard initial count reached events) /\
 forall after,tagged_tree_runs impl rho initial(TWhile loc invariant guard body)after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n initial after protected Q /\
 exists structured,supported_tree_effect_run(recursive_read_predicates canonical table nl)nl demand pre impl rho initial(TWhile loc invariant guard body)after structured.
Proof.
 intros Policy Model Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb Keep Checked Valid.
 pose proof(@check_supported_loop_resources_certifies(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select s n loc log
 (fun checked logs=>exec_observed_loop demand fuel canonical check table nl cert kb keep selected select loc run tags checked invariant guard n logs Q)
 final rho initial Model ltac:(intros checked logs; apply exec_observed_loop_keeps; assumption)Checked Valid)as Resources.
 destruct(@supported_loop_resource_scopes(recursive_read_predicates canonical table nl)nl demand pre post impl body rho guard initial n tags owned seen kb selected select Bg Bb Access Resources)
 as[BodyScope ExitScope].
 unfold exec_certified_supported_loop,check_supported_loop_resources in Checked; cbn[addcheck]in Checked.
 set(vc:=HVC loc(freeze s)(supported_loop_resource_goal(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select n))in *.
 set(checked_state:=State(freeze s)(vc::vcs s))in *.
 assert(models(recursive_read_predicates canonical table nl)nl rho checked_state initial)as CheckedModel by exact Model.
 destruct(@exec_verified_observed_loop_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run(fun r w after=>tagged_tree_runs impl r w body after)(borrowed_tree_vars pre post body)RunKeep
 ltac:(intros r r' before after Agree Run; exact(@borrowed_tree_runs_agree pre post impl r r' before body after Run Agree))RunSound
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)
 ltac:(intros r r' before after events Agree E; exact(@supported_body_effects_agree(recursive_read_predicates canonical table nl)nl demand pre post impl body r r' before after events Agree E))RunEffects
 ltac:(intros r before after events E; exact(supported_body_effects_sound E))
 rho n tags checked_state initial owned seen protected invariant guard kb selected select loc(vc::log)Q final
 Policy CheckedModel Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb BodyScope ExitScope Keep Checked Valid)as[Prefixes All].
 split; [exact Prefixes|]. intros after Actual.
 destruct(@tagged_while_runs_has_prefix impl rho initial loc invariant guard body after Actual)as[count[Prefix Zero]].
 split; [exact(All count after Prefix Zero)|].
 destruct(Prefixes count after Prefix)as[Effect[Cut[events Trace]]].
 destruct(supported_body_prefix_projects Trace)as[structured[Tree Project]].
 exists structured; eapply supported_prefix_completes; eassumption.
Qed.
Variable safe:valuation->world->Prop.
Hypothesis SafeAgree:forall rho rho' w,agree_on(borrowed_tree_vars pre post body)rho rho' ->safe rho w ->safe rho' w.
Hypothesis RunSafe:forall rho w tags s n log Q final owned protected,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->finite_world w ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->safe rho w.
Theorem exec_certified_supported_loop_prefix_safe rho n tags s initial owned seen protected invariant guard kb selected select loc log Q final :
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned seen ->
 subperm seen protected ->disjoint owned protected ->subperm protected(wperm initial) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n(borrowed_tree_vars pre post body) ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 finite_world initial ->
 (forall before after,finite_world before ->tagged_tree_runs impl rho before body after ->finite_world after) ->
 forall count reached,body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho guard initial count reached ->
 (exists value,cevaluates rho reached guard value) /\forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
 intros Policy Model Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb Keep Checked Valid Fin FiniteRuns.
 pose proof(@check_supported_loop_resources_certifies(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select s n loc log
 (fun checked logs=>exec_observed_loop demand fuel canonical check table nl cert kb keep selected select loc run tags checked invariant guard n logs Q)
 final rho initial Model ltac:(intros checked logs; apply exec_observed_loop_keeps; assumption)Checked Valid)as Resources.
 destruct(@supported_loop_resource_scopes(recursive_read_predicates canonical table nl)nl demand pre post impl body rho guard initial n tags owned seen kb selected select Bg Bb Access Resources)
 as[BodyScope ExitScope].
 unfold exec_certified_supported_loop,check_supported_loop_resources in Checked; cbn[addcheck]in Checked.
 set(vc:=HVC loc(freeze s)(supported_loop_resource_goal(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select n))in *.
 set(checked_state:=State(freeze s)(vc::vcs s))in *.
 assert(models(recursive_read_predicates canonical table nl)nl rho checked_state initial)as CheckedModel by exact Model.
 exact(@exec_verified_observed_loop_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run(fun r w after=>tagged_tree_runs impl r w body after)(borrowed_tree_vars pre post body)RunKeep
 ltac:(intros r r' before after Agree Run; exact(@borrowed_tree_runs_agree pre post impl r r' before body after Run Agree))RunSound
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)
 ltac:(intros r r' before after events Agree E; exact(@supported_body_effects_agree(recursive_read_predicates canonical table nl)nl demand pre post impl body r r' before after events Agree E))RunEffects
 ltac:(intros r before after events E; exact(supported_body_effects_sound E))
 safe SafeAgree RunSafe
 rho n tags checked_state initial owned seen protected invariant guard kb selected select loc(vc::log)Q final
 Policy CheckedModel Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb BodyScope ExitScope Keep Checked Valid Fin FiniteRuns).
Qed.

End CertifiedLoop.
