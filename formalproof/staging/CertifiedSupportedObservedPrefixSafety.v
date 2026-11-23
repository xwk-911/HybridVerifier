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
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety
 TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import BorrowedSourceTree ConsumeBounds ObservedReadPartition ObservedProgramFrameSound ObservedProgram ObservedPrefixSafety.
From HybridQCP Require Import ObservedTreeReadiness ObservedLoopExecutor ObservedLoopSafety ObservedRewrite.

From HybridQCP Require Import ObservedSourceTree.
From HybridQCP Require Import ObservedSupportedCallFrame SupportedObservedSourceTree SupportedObservedProgram.
From HybridQCP Require Import ObservedScope ObservedDeclaration BorrowedPreparedScope BorrowedScopeCPSFrame.
From HybridQCPWork Require Import SupportedObservedEffects SupportedObservedCallReadiness SupportedObservedTreeEffects SupportedObservedEffectAgreement
 CertifiedSupportedObservedLoop CertifiedSupportedObservedReadiness CertifiedSupportedObservedSourceTree CertifiedSupportedObservedTreeReadiness.
From HybridQCP Require Import SupportedObservedPrefixSafety ObservedScopeSafety TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution.
From HybridQCPWork Require Import CertifiedSupportedObservedPreservation.
Theorem exec_certified_supported_tree_prefix_safe fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 forall p,certified_tree_scoped p ->observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post p
 (fun tags s n log Q=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 assert(forall p,access_tree_keeps(fun tags s n log Q=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q))as TreeKeep by(apply exec_certified_supported_tree_keeps).
 pose proof(@exec_certified_supported_tree_preserves_and_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 (machine_returns machine)pre post cert keep select write_update call_update du lu code config own_select Policy Contracts WU WS CU CS DU DS LU LS)as Results.
 assert(forall p,certified_tree_scoped p ->observed_tree_correct pred nl(machine_returns machine)pre post p
 (fun tags s n log Q=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q))as TreeCorrect by(intros p Scoped; exact(proj1(Results p Scoped))).
 assert(forall p,certified_tree_scoped p ->supported_tree_calls_checker pred nl demand(machine_returns machine)pre post p
 (fun tags s n log Q=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q))as TreeReady by(intros p Scoped; exact(proj2(Results p Scoped))).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd];
 intros Ready rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Run Valid.
 - exact(@exec_supported_observed_program_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update code Policy Contracts CalleeSafe WU WS CU CS
 p rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid).
 - destruct Ready as[ReadyA ReadyB].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select b ts st next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply TreeKeep,Keep).
   split; [eapply(IHa ReadyA); eassumption|]. intros middle Actual.
   destruct(TreeCorrect a ReadyA rho w middle tags s n log Tail final owned borrowed Model Wf Bound Va Shape Access TailKeep Run Valid Actual)as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@borrowed_tree_prefix_safe_agree b pre post machine rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply(IHb ReadyB); [exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)| |exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
     eapply tagged_tree_finite; [exact FiniteCalls|exact Actual|exact Fin].
 - destruct Ready as[ReadyYes ReadyNo].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select yes tags st(next_symbol out)ll Q)
   (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select no tags st(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply TreeKeep,Keep|intros st ll; apply TreeKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model pred rho1 w tags owned borrowed)as Ac1
   by(eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
   assert(map snd tags=h(freeze(output_state answer)))as Sh1 by congruence.
   unfold K in Branch; exists(denote rho1(output_value answer)); split; [exact Eval|].
   destruct(Nat.eq_dec(denote rho1(output_value answer))0)as[Zero|Nonzero].
   + split; [intro H; contradiction|intros _].
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@borrowed_tree_prefix_safe_agree no pre post machine rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply(IHn ReadyNo); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@borrowed_tree_prefix_safe_agree yes pre post machine rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply(IHy ReadyYes); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
 - pose proof Ready as ReadyBody.
   eapply(@observed_scope_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T
 (fun ts st next ll K=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select body ts st next ll K)
 (fun r before after=>tagged_tree_runs(machine_returns machine)r before body after)(borrowed_tree_vars pre post body)
 (fun r before=>tagged_tree_prefix_safe machine r before body)DU DS LU LS(TreeKeep body)).
   + intros; eapply borrowed_tree_runs_agree; eassumption.
   + intros; eapply borrowed_tree_prefix_safe_agree; eassumption.
   + exact(TreeCorrect body ReadyBody).
   + exact(IH ReadyBody).
   + exact Model.
   + exact Wf.
   + exact Bound.
   + exact Vars.
   + exact Fin.
   + exact Shape.
   + exact Access.
   + exact Keep.
   + exact Run.
   + exact Valid.
 - cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bb].
   destruct Access as[seen[Part[Apart Sub]]].
   set(stable:=union_perm seen borrowed).
   assert(subperm seen stable)as SeenStable by(intros x H; left; exact H).
   assert(subperm borrowed stable)as BorrowStable by(intros x H; right; exact H).
   assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Part))x Own Read)|exact(Apart x Own Private)]).
   assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Part))); right; exact Read|apply Sub,Private]).
   exact(@exec_certified_supported_loop_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   cert(tagged_keep_consume(config loc s))(machine_returns machine)pre post body
   (fun ts st next ll K=>exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select body ts st next ll K)(TreeKeep body)(TreeCorrect body Ready)
   ltac:(intros; eapply checked_body_has_effects with(post:=post); [exact Contracts|exact(TreeReady body Ready)|eassumption..])
   (fun r before=>tagged_tree_prefix_safe machine r before body)
   ltac:(intros r r' before Agree Safe; exact(@borrowed_tree_prefix_safe_agree body pre post machine r r' before Agree Safe))(IH Ready)
   rho n tags s w owned seen stable inv g(tagged_keep_body(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc log Q final
   Policy Model Wf Bound Shape Part SeenStable OwnedStable StableSub Bi Bg Bb Keep Run Valid Fin
   ltac:(intros before after F Actual; exact(@tagged_tree_finite(machine_returns machine)rho before body after FiniteCalls Actual F))).
 - exact I.
Qed.

Theorem exec_certified_supported_tree_prefix_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 forall p,certified_tree_scoped p ->
 forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(borrowed_tree_vars pre post p) ->finite_world w ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_supported_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_tree_prefix_safe machine rho w p /\
 forall after,tagged_tree_runs(machine_returns machine)rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls p Scoped rho w tags s n log Q final owned protected Model Wf Bound Vars Fin Shape Access Keep Checked Valid.
 split.
 - exact(@exec_certified_supported_tree_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 machine pre post cert keep select write_update call_update du lu code config own_select Policy Contracts CalleeSafe WU WS CU CS DU DS LU LS FiniteCalls
 p Scoped rho w tags s n log Q final owned protected Model Wf Bound Vars Fin Shape Access Keep Checked Valid).
 - exact(@exec_certified_supported_tree_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 (machine_returns machine)pre post cert keep select write_update call_update du lu code config own_select Policy Contracts WU WS CU CS DU DS LU LS
 p Scoped rho w tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Checked Valid).
Qed.
