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
From HybridQCP Require Import SupportedObservedEffects SupportedObservedTreeEffects SupportedObservedEffectAgreement SupportedObservedLoopResources
 VerifiedObservedLoopCutpoints VerifiedObservedLoopExecutor VerifiedObservedLoopSafety.
From HybridQCP Require Import StructuredEffects CertifiedSupportedObservedLoop VerifiedObservedLoopEvidence.
From HybridQCPWork Require Import ObservedContractValuation ScopedObservedTreeInterfaces ScopedObservedEffects.
Section ScopedLoop.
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
Hypothesis BodyCorrect:scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post body run.
Hypothesis BodyReady:scoped_observed_tree_calls_checker(recursive_read_predicates canonical table nl)nl demand impl pre post body run.
Lemma contextual_body_preserves:forall rho w after tags s n log Q final owned protected,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body rho w after ->observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after protected Q.
Proof.
 intros rho w after tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Checked Valid[Actual Context].
 exact(@BodyCorrect rho w after tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid Actual).
Qed.
Lemma contextual_body_has_effects:forall rho w after tags s n log Q final owned protected,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body rho w after ->exists events,supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body rho w after events.
Proof.
 intros rho w after tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Checked Valid[Actual Context].
 pose proof(@BodyReady rho w tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid)as Ready.
 destruct(@actual_supported_tree_run_has_effects_at(recursive_read_predicates canonical table nl)nl demand pre post impl rho w body after Actual Context Ready)as[structured Trace].
 exists(project_events structured),structured; auto.
Qed.
Theorem exec_scoped_certified_loop_preserves rho n tags s initial owned seen protected invariant guard kb selected select loc log Q final :
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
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
 intros Policy Context Model Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb Keep Checked Valid.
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
 cert keep run(contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body)(borrowed_tree_vars pre post body)RunKeep
 ltac:(intros r r' before after Agree Run; exact(@contextual_tree_runs_agree(recursive_read_predicates canonical table nl)nl demand impl pre post body r r' before after Agree Run))contextual_body_preserves
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)
 ltac:(intros r r' before after events Agree E; exact(@supported_body_effects_agree(recursive_read_predicates canonical table nl)nl demand pre post impl body r r' before after events Agree E))contextual_body_has_effects
 ltac:(intros r before after events E; exact(supported_body_effects_sound E))
 rho n tags checked_state initial owned seen protected invariant guard kb selected select loc(vc::log)Q final
 Policy CheckedModel Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb ltac:(destruct BodyScope as[retained[Included Scoped]]; exists retained; split; [exact Included|];
 intros count reached events Prefix; apply(Scoped count reached events); eapply borrowed_effect_prefix_relation_map with(runs:=contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body);
 [intros before after Actual; exact(proj1 Actual)|exact Prefix]) ltac:(intros rhoE next residual remaining Agree Le B Sh M Ac count reached events Prefix;
 apply(ExitScope rhoE next residual remaining Agree Le B Sh M Ac count reached events); eapply borrowed_effect_prefix_relation_map with(runs:=contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body);
 [intros before after Actual; exact(proj1 Actual)|exact Prefix]) Keep Checked Valid)as[PrefixesC AllC].
 assert(forall count reached,body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho guard initial count reached ->
 protected_call_effect initial protected reached /\borrowed_loop_cutpoint(recursive_read_predicates canonical table nl)nl demand rho invariant guard reached protected /\
 exists events,borrowed_effect_prefix(fun r w after=>tagged_tree_runs impl r w body after)
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)rho guard initial count reached events)as Prefixes.
 { intros count reached Prefix; destruct(PrefixesC count reached ltac:(eapply body_prefix_relation_map with(runs:=fun r before after=>tagged_tree_runs impl r before body after); [intros before result Actual0; split; [exact Actual0|exact Context]|exact Prefix]))as[Effect[Cut[events Trace]]].
   split; [exact Effect|]. split; [exact Cut|]. exists events; eapply borrowed_effect_prefix_relation_map with(runs:=contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body);
   [intros before result Actual0; exact(proj1 Actual0)|exact Trace]. }
 split; [exact Prefixes|]. intros after Actual.
 destruct(@tagged_while_runs_has_prefix impl rho initial loc invariant guard body after Actual)as[count[Prefix Zero]].
 split; [exact(AllC count after ltac:(eapply body_prefix_relation_map with(runs:=fun r before after=>tagged_tree_runs impl r before body after); [intros before result Actual0; split; [exact Actual0|exact Context]|exact Prefix]) Zero)|].
 destruct(Prefixes count after Prefix)as[Effect[Cut[events Trace]]].
 destruct(supported_body_prefix_projects Trace)as[structured[Tree Project]].
 exists structured; eapply supported_prefix_completes; eassumption.
Qed.
Variable evidence:valuation->world->Prop.
Hypothesis EvidenceAgree:forall rho rho' w,agree_on(borrowed_tree_vars pre post body)rho rho' ->evidence rho w ->evidence rho' w.
Hypothesis BodyEvidence:forall rho w tags s n log Q final owned protected,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post body) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->evidence rho w.
Theorem exec_scoped_certified_loop_evidence rho n tags s initial owned seen protected invariant guard kb selected select loc log Q final :
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body) ->
 models(recursive_read_predicates canonical table nl)nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho initial tags owned seen ->
 subperm seen protected ->disjoint owned protected ->subperm protected(wperm initial) ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n(borrowed_tree_vars pre post body) ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix(fun r w after=>tagged_tree_runs impl r w body after)rho guard initial count reached ->
 (exists value,cevaluates rho reached guard value) /\forall value,cevaluates rho reached guard value ->value<>0 ->evidence rho reached.

Proof.
 intros Policy Context Model Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb Keep Checked Valid.
 pose proof(@check_supported_loop_resources_certifies(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select s n loc log
 (fun checked logs=>exec_observed_loop demand fuel canonical check table nl cert kb keep selected select loc run tags checked invariant guard n logs Q)
 final rho initial Model ltac:(intros checked logs; apply exec_observed_loop_keeps; assumption)Checked Valid)as Resources.
 destruct(@supported_loop_resource_scopes(recursive_read_predicates canonical table nl)nl demand pre post impl body rho guard initial n tags owned seen kb selected select Bg Bb Access Resources)
 as[BodyScope ExitScope].
 unfold exec_certified_supported_loop,check_supported_loop_resources in Checked; cbn[addcheck]in Checked.
 set(vc:=HVC loc(freeze s)(supported_loop_resource_goal(recursive_read_predicates canonical table nl)nl demand pre body tags kb selected select n))in *.
 set(checked_state:=State(freeze s)(vc::vcs s))in *.
 assert(models(recursive_read_predicates canonical table nl)nl rho checked_state initial)as CheckedModel by exact Model.
 pose proof(@exec_verified_observed_loop_evidence fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep run(contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body)(borrowed_tree_vars pre post body)RunKeep
 ltac:(intros r r' before after Agree Run; exact(@contextual_tree_runs_agree(recursive_read_predicates canonical table nl)nl demand impl pre post body r r' before after Agree Run))contextual_body_preserves
 (supported_body_effects(recursive_read_predicates canonical table nl)nl demand pre impl body)
 ltac:(intros r r' before after events Agree E; exact(@supported_body_effects_agree(recursive_read_predicates canonical table nl)nl demand pre post impl body r r' before after events Agree E))contextual_body_has_effects
 ltac:(intros r before after events E; exact(supported_body_effects_sound E))
 (fun r w=>observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post r(borrowed_tree_vars pre post body) ->evidence r w)
 ltac:(intros r r' before Agree Safe Ctx; apply(@EvidenceAgree r r' before Agree); apply Safe;
 eapply observed_context_agree; [intros z H; symmetry; apply Agree,H|exact Ctx])
 ltac:(intros r before ts st next ll K done own private M W B Vars Sh Ac KeepK Step Good Ctx;
 exact(@BodyEvidence r before ts st next ll K done own private Ctx M W B Vars Sh Ac KeepK Step Good))
 rho n tags checked_state initial owned seen protected invariant guard kb selected select loc(vc::log)Q final
 Policy CheckedModel Wf Bound Shape Access SeenProtected OwnedProtected ProtectedSub Bi Bg Bb ltac:(destruct BodyScope as[retained[Included Scoped]]; exists retained; split; [exact Included|];
 intros count reached events Prefix; apply(Scoped count reached events); eapply borrowed_effect_prefix_relation_map with(runs:=contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body);
 [intros before after Actual; exact(proj1 Actual)|exact Prefix]) ltac:(intros rhoE next residual remaining Agree Le B Sh M Ac count reached events Prefix;
 apply(ExitScope rhoE next residual remaining Agree Le B Sh M Ac count reached events); eapply borrowed_effect_prefix_relation_map with(runs:=contextual_tree_runs(recursive_read_predicates canonical table nl)nl demand impl pre post body);
 [intros before after Actual; exact(proj1 Actual)|exact Prefix]) Keep Checked Valid)as LoopReady.
 intros count reached Prefix; destruct(LoopReady count reached ltac:(eapply body_prefix_relation_map with(runs:=fun r before after=>tagged_tree_runs impl r before body after); [intros before result Actual0; split; [exact Actual0|exact Context]|exact Prefix]))as[Guard Ready].
 split; [exact Guard|]. intros value Eval Nonzero; exact(Ready value Eval Nonzero Context).
Qed.

End ScopedLoop.
