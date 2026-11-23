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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume MemoryFrame WriteBounds HybridCallBoundary PartitionedTaggedSource.
From HybridQCP Require Import BorrowedSourceProduction.
From HybridQCP Require Import ReturnCall TemplateCall CallBounds Expressions.
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite.
From HybridQCP Require Import FreshCall.
From HybridQCP Require Import BorrowedSourceReturnCall.
From HybridQCP Require Import CallArguments SupportedSourceExit ConditionalEval.
From HybridQCP Require Import BorrowedArguments BorrowedFreshSourceCall.
From HybridQCP Require Import BorrowedSourceCallEntry.
From HybridQCP Require Import BorrowedSourceCallSound.
From HybridQCP Require Import ProgramExec BorrowedProgram.
From HybridQCP Require Import BorrowedProgramAssignment BorrowedRestoredAssignment WriteCPS.
From HybridQCP Require Import BorrowedSourceProgramSound BorrowedProgramCall.
From HybridQCP Require Import BorrowedProgramInstance.
From HybridQCP Require Import BorrowedProgramFrameSound BorrowedProgramCallFrame BorrowedRestoredAssignmentFrame.
From HybridQCP Require Import BorrowedProgramFrameInstance EvaluationHeapSound BorrowedTree CallPrefixSafety CallWritebackSafety PartitionedSourcePrefixProgram ProgramPrefixMachine.

From HybridQCP Require Import BorrowedPrefixSafety.
From HybridQCP Require Import ObservedReadPartition ObservedAssignmentFrame ObservedSourceCall ObservedProgramFrameSound ObservedProgram.
From HybridQCP Require Import ObservedSupportedCallFrame SupportedObservedSourceCall SupportedObservedProgram.
From HybridQCP Require Import HybridEffects.
From HybridQCPWork Require Import SupportedObservedEffects.
Lemma supported_program_calls_ready_agree p :forall pred nl demand pre post impl rho rho' w,
 agree_on(source_access_program_vars pre post p)rho rho' ->supported_program_calls_ready pred nl demand pre impl rho w p ->
 supported_program_calls_ready pred nl demand pre impl rho' w p.
Proof.
 induction p as[|loc lhs rhs T|loc fn es x T|a IHa b IHb|g a IHa b IHb]; intros pred nl demand pre post impl rho rho' w Agree Ready; cbn in Agree,Ready|-*.
 - exact I.
 - exact I.
 - intros values Eval.
   assert(arguments_evaluate rho w es values)as Eval0 by(eapply arguments_evaluate_agree; [|exact Eval]; intros z H; symmetry; apply Agree,in_or_app; left; exact H).
   destruct(Ready values Eval0)as[logical[Sub Meaning]]; exists logical; split; [exact Sub|].
   apply(@read_source_agree(pre fn)pred(supported_nl nl demand(wperm w))rho rho' values w logical); [|exact Meaning].
   intros z H; apply Agree,in_or_app; right; apply in_or_app; left; exact H.
 - destruct Ready as[A B]; split.
   + eapply(IHa pred nl demand pre post impl rho rho' w); [intros z H; apply Agree,in_or_app; left; exact H|exact A].
   + intros middle Run; eapply(IHb pred nl demand pre post impl rho rho' middle); [intros z H; apply Agree,in_or_app; right; exact H|apply B].
     eapply(@source_access_program_runs_agree pre post impl rho' rho); [exact Run|intros z H; symmetry; apply Agree,in_or_app; left; exact H].
 - intros value Eval.
   assert(cevaluates rho w g value)as Eval0 by(eapply cevaluates_agree; [|exact Eval]; intros z H; symmetry; apply Agree,in_or_app; left; exact H).
   destruct(Ready value Eval0)as[A B]; split; intro Enabled; [eapply(IHa pred nl demand pre post impl rho rho' w)|eapply(IHb pred nl demand pre post impl rho rho' w)];
   try(intros z H; apply Agree,in_or_app; right; apply in_or_app; auto); auto.
Qed.
Theorem exec_supported_observed_program_calls_ready fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn(pre fn)(post fn)) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 forall p rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->supported_program_calls_ready(recursive_read_predicates canonical table nl)nl demand pre impl rho w p.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post cert keep select write_update call_update code
 Policy Contracts WU WS CU CS.
 assert(forall p,access_tree_keeps(fun ts st next ll K=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post ts st p next ll K))as ProgramKeep.
 { intros p ts st next ll K KeepK v H; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply supported_observed_access_call_keeps|exact KeepK|exact H]. }
 induction p as[|loc lhs rhs T|loc fn es x T|a IHa b IHb|guard yes IHy no IHn];
 intros rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid.
 - exact I.
 - exact I.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Spec]; apply below_app in Spec as[Pre Post].
   destruct(@exec_supported_observed_source_call_partial_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rho s w loc fn es x T n(pre fn)(post fn)cert keep(select fn)call_update code impl tags owned borrowed log Q final
   Policy(Contracts fn)CU CS Model Wf Bound Expr Pre Post Shape Access Keep Run Valid)
   as(values & address & Args & Address & Supported & Returns).
   intros actual_values ActualArgs; assert(values=actual_values)by(eapply arguments_evaluate_deterministic; eassumption); subst actual_values; exact Supported.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post ts st b next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply ProgramKeep,Keep).
   split; [eapply IHa; eassumption|]. intros middle Actual.
   destruct(@exec_supported_observed_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
    impl pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS
   a rho w middle tags s n log Tail final owned borrowed Model Wf Bound Va Shape Access TailKeep Run Valid Actual)
   as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & next_owned & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@supported_program_calls_ready_agree b(recursive_read_predicates canonical table nl)nl demand pre post impl rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply IHb; [exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol out)ll Q)
   (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply ProgramKeep,Keep|intros st ll; apply ProgramKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
   Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed)as Ac1
   by(eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
   assert(map snd tags=h(freeze(output_state answer)))as Sh1 by congruence.
   unfold K in Branch.
   intros actual_value ActualEval.
   assert(denote rho1(output_value answer)=actual_value)as Value by(eapply cevaluates_deterministic; [exact Eval|exact ActualEval]).
   split.
   + intro Nonzero.
     assert(prop_meaning(truthy(output_value answer))rho1)as TrueGuard by(cbn; rewrite Value; exact Nonzero).
     destruct(@branch_true_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 TrueGuard ltac:(intros st ll; apply ProgramKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@supported_program_calls_ready_agree yes(recursive_read_predicates canonical table nl)nl demand pre post impl rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply IHy; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + intro Zero.
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; rewrite Value,Zero; congruence).
     destruct(@branch_false_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@supported_program_calls_ready_agree no(recursive_read_predicates canonical table nl)nl demand pre post impl rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply IHn; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
Qed.
Theorem verified_supported_program_has_effects fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn(pre fn)(post fn)) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl )call_update ->call_updater_scoped call_update ->
 forall p rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->forall after,program_runs impl rho w p after ->exists events,
 supported_effect_run(recursive_read_predicates canonical table nl)nl demand pre impl rho w p after events /\
 traced_frame events w after /\traced_storage events w after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post cert keep select write_update call_update code
 Policy Contracts WU WS CU CS p rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid after Actual.
 pose proof(@exec_supported_observed_program_calls_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS p rho w tags s n log Q final owned borrowed
 Model Wf Bound Vars Shape Access Keep Run Valid)as Ready.
 destruct(@actual_supported_program_has_effects(recursive_read_predicates canonical table nl)nl demand pre post impl rho w p after Contracts Actual Ready)as[events Trace].
 exists events; split; [exact Trace|apply(supported_effects_preserve Trace)].
Qed.
