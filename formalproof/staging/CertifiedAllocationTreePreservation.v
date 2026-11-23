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
From HybridQCP Require Import SupportedObservedEffects SupportedObservedCallReadiness SupportedObservedTreeEffects SupportedObservedEffectAgreement
 CertifiedSupportedObservedLoop CertifiedSupportedObservedReadiness CertifiedSupportedObservedSourceTree CertifiedSupportedObservedTreeReadiness.
From HybridQCP Require Import ObservedContractValuation ScopedObservedTreeInterfaces ScopedObservedProgram ScopedObservedCallReadiness ScopedObservedLoopInterface ScopedObservedScope.
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import AllocatorObservedProgram AllocatorObservedProgramReadiness CertifiedAllocationRegions CertifiedAllocatorObservedTree.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree.
Theorem exec_scoped_certified_allocation_tree_preserves_and_ready fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 forall p,certified_tree_scoped p ->
 scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post p
 (fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q) /\
 scoped_observed_tree_calls_checker(recursive_read_predicates canonical table nl)nl demand impl pre post p
 (fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 assert(forall p,access_tree_keeps(fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q))as TreeKeep by(apply exec_certified_allocation_tree_keeps).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd]; intro Scoped.
 - split.
   { intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
     inversion Actual; subst; eapply(@exec_scoped_certified_allocation_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
     impl pre post allocation regions primitive cert keep select write_update call_update code Policy Allocator RegionScope WU WS CU CS); eassumption. }
   { intros rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid.
     eapply(@exec_scoped_certified_allocation_program_calls_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
     impl pre post allocation regions primitive cert keep select write_update call_update code Policy Allocator RegionScope WU WS CU CS); eassumption. }
 - destruct Scoped as[Sa Sb]; destruct(IHa Sa)as[CorrectA ReadyA]; destruct(IHb Sb)as[CorrectB ReadyB]; split.
   { intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post a))as CtxA
     by(eapply observed_context_append_left; exact Context).
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post b))as CtxB
     by(eapply observed_context_append_right; exact Context).
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   inversion Actual; subst.
   destruct(@CorrectA rho w middle tags s n log
     (fun tags1 n1 s1 ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select b tags1 s1 n1 ll Q)final owned borrowed
     CtxA Model Wf Bound Va Shape Access
     ltac:(intros tags1 n1 s1 ll; apply TreeKeep,Keep)Run Valid ltac:(eassumption))
    as[First Effect1].
   destruct First as(rho1 & n1 & s1 & tags1 & owned1 & ll & lf & Agree & Le & M1 & W1 & B1 & S1 & A1 & Step & Vl & Vf);
   assert(tagged_tree_runs impl rho1 middle b after)as Rb1 by
     (eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vb Agree)]);
   destruct(@CorrectB rho1 middle after tags1 s1 n1 ll Q lf owned1 borrowed
   ltac:(eapply observed_context_agree; [exact(bounded_agreement Vb Agree)|exact CtxB])M1 W1 B1
   (@below_mono n n1 _ Le Vb)S1 A1 Keep Step Vf Rb1)as[Post Effect2].
   split; [eapply observed_program_post_weaken; eassumption|eapply protected_effect_compose; eassumption].
 }
   { intros rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid.
     assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post a))as CtxA
     by(eapply observed_context_append_left; exact Context).
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post b))as CtxB
     by(eapply observed_context_append_right; exact Context).
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
     set(Tail:=fun ts next st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select b ts st next ll Q).
     assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply TreeKeep,Keep).
     split; [eapply ReadyA; eassumption|]. intros middle Actual.
     destruct(@CorrectA rho w middle tags s n log Tail final owned borrowed CtxA Model Wf Bound Va Shape Access TailKeep Run Valid Actual)as[Post Effect].
     destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
     eapply(@supported_tree_calls_ready_agree b pred nl demand pre post impl rho1 rho middle).
     + intros z H; apply Agree,Vb,H.
     + eapply ReadyB; [eapply observed_context_agree; [exact(bounded_agreement Vb Agree)|exact CtxB]|exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf]. }
 - destruct Scoped as[Sy Sn]; destruct(IHy Sy)as[CorrectYes ReadyYes]; destruct(IHn Sn)as[CorrectNo ReadyNo]; split.
   { intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post yes))as CtxYes.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post no))as CtxNo.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   cbn[exec_certified_allocation_tree]in Run.
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
    (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol out)ll Q)
    (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KKeep.
   { intros out v Member; unfold K; apply branch_keeps_log;
     [intros st ll; apply TreeKeep,Keep|intros st ll; apply TreeKeep,Keep|exact Member]. }
   destruct(@ceval_sound_same_heap_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bound Vg
     ltac:(discriminate)KKeep Run Valid)
    as(rho1 & evaluated & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model pred rho1 w tags owned borrowed)as A1.
   { eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]. }
   assert(map snd tags=h(freeze(output_state evaluated)))as S1 by congruence.
   unfold K in Branch.
   inversion Actual; subst.
   + match goal with E:cevaluates rho w guard ?v,N:?v<>0|-_=>
     assert(denote rho1(output_value evaluated)=v)as Value by(eapply cevaluates_deterministic; [exact Eval|exact E]);
     assert(prop_meaning(truthy(output_value evaluated))rho1)as Truth by(exact(eq_ind_r(fun z=>z<>0)N Value)) end.
     destruct(@branch_true_sound pred nl rho1(output_state evaluated)w check(truthy(output_value evaluated))
       (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol evaluated)ll Q)
       (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 Truth
       ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)
       as[lf[Step[Good ModelBranch]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply(CorrectYes); [eapply observed_context_agree; [exact(bounded_agreement Vy Agree)|exact CtxYes]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vy)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vy Agree)].
   + match goal with E:cevaluates rho w guard 0|-_=>
     assert(denote rho1(output_value evaluated)=0)as Value by(eapply cevaluates_deterministic; [exact Eval|exact E])end.
     assert(~prop_meaning(truthy(output_value evaluated))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound pred nl rho1(output_state evaluated)w check(truthy(output_value evaluated))
       (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol evaluated)ll Q)
       (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 FalseGuard Branch BranchValid)
       as[before[lf[Step[Good ModelBranch]]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply(CorrectNo); [eapply observed_context_agree; [exact(bounded_agreement Vn Agree)|exact CtxNo]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vn)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vn Agree)].
 }
   { intros rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid.
assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post yes))as CtxYes.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post no))as CtxNo.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol out)ll Q)
   (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply TreeKeep,Keep|intros st ll; apply TreeKeep,Keep|exact H]. }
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
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 TrueGuard ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@supported_tree_calls_ready_agree yes(recursive_read_predicates canonical table nl)nl demand pre post impl rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply ReadyYes; [eapply observed_context_agree; [exact(bounded_agreement Vy Agree)|exact CtxYes]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + intro Zero.
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; rewrite Value,Zero; congruence).
     destruct(@branch_false_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@supported_tree_calls_ready_agree no(recursive_read_predicates canonical table nl)nl demand pre post impl rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply ReadyNo; [eapply observed_context_agree; [exact(bounded_agreement Vn Agree)|exact CtxNo]|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good]. }
 - destruct(IH Scoped)as[CorrectBody ReadyBody]; split.
   { intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[exec_certified_allocation_tree]in Run; inversion Actual; subst.
   eapply(@scoped_observed_scope_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   du lu code loc x T(fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body ts st next ll K)impl pre post body DU DS LU LS(TreeKeep body)CorrectBody);
   eassumption. }
   { intros rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid.
     intros address entered Declare.
     set(K:=fun out_tags last out logs=>leave_prepared_slot_cps fuel pred check table lu code loc(gamma(freeze s))(Sym n)T out_tags out last logs Q).
     assert(forall ts next,preserves_log(K ts next))as KK by(intros ts next st ll; apply leave_prepared_slot_keeps,Keep).
     destruct(@declaration_observed_sound pred nl rho du code loc tags s w x T n log
     (fun entered_tags next entered ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body entered_tags entered next ll K)final address entered owned borrowed
     (@recursive_read_predicates_local canonical table nl Local)DU DS Model Wf Bound Shape Access
     ltac:(intros ts next st ll; apply TreeKeep,KK)Run Valid Declare)
     as(rho1 & st & Agree & Addr & M1 & W1 & B1 & Sh1 & Ac1 & Tb1 & BodyRun & Vl1).
     eapply(@supported_tree_calls_ready_agree body pred nl demand pre post impl rho1 rho entered).
     + intros z H; apply Agree,Vars,H.
     + eapply ReadyBody; [eapply observed_context_agree; [exact(bounded_agreement Vars Agree)|exact Context]|exact M1|exact W1|exact B1|exact(@below_mono n(S n)_(Nat.le_succ_diag_r n)Vars)|exact Sh1|exact Ac1|exact KK|exact BodyRun|exact Valid]. }
 - destruct(IH Scoped)as[CorrectBody ReadyBody]; split.
   { intros rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual.
     exact(@scoped_certified_supported_loop_correct fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
     cert(tagged_keep_consume(config loc s))impl pre post body
     (fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body ts st next ll K)(TreeKeep body)CorrectBody ReadyBody Policy
     (tagged_keep_body(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc inv g
     rho w after tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid Actual). }
   { intros rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid.
     exact(@scoped_certified_supported_loop_calls_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
     cert(tagged_keep_consume(config loc s))impl pre post body
     (fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body ts st next ll K)(TreeKeep body)CorrectBody ReadyBody Policy
     (tagged_keep_body(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc inv g
     rho w tags s n log Q final owned borrowed Context Model Wf Bound Vars Shape Access Keep Run Valid). }
 - destruct Scoped as[ChooseScope UpdateScope]; split.
   { intros rho w after tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid Actual.
     eapply(@observed_rewrite_tree_correct pred nl cert check code own_select impl pre post loc lhs rhs choose upd
     Sound Policy UpdateScope ltac:(intros st next B; apply ChooseScope; [exact B|intros z F; contradiction])); eassumption. }
   { unfold scoped_observed_tree_calls_checker; intros; exact I. }
Qed.


Theorem exec_scoped_certified_allocation_tree_preserves fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 forall p,certified_tree_scoped p ->
 forall rho w tags s n log Q final owned borrowed,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post p) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(borrowed_tree_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall after,tagged_tree_runs impl rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS p Scoped rho w tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid after Actual.
 exact(proj1(@exec_scoped_certified_allocation_tree_preserves_and_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS p Scoped)
 rho w after tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid Actual).
Qed.
