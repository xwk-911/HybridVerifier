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
From HybridQCP Require Import SupportedObservedPrefixSafety ObservedScopeSafety TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution.
From HybridQCP Require Import CertifiedSupportedObservedPreservation.
From HybridQCP Require Import TreeContractReady ScopedObservedPreservation ScopedObservedLoop ScopedObservedTreeInterfaces ObservedContractValuation.
From HybridQCP Require Import DeclaredCallArguments ObservedAdmissionContext ScopedContractReadyAgreement ScopedObservedProgramAdmissions ScopedObservedScopeAdmissions.
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import ScopedAllocatorObservedSourceCall AllocatorObservedProgram AllocatorObservedProgramReadiness CertifiedAllocationRegions CertifiedAllocatorObservedTree AllocatorObservedTreePreservation AllocatorObservedProgramAdmissions.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree CertifiedAllocationTreePreservation CertifiedAllocationProgramAdmissions.
Theorem exec_scoped_certified_allocation_tree_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness impl ->forall p,certified_tree_scoped p ->
 scoped_tree_admissions_checker(recursive_read_predicates canonical table nl)nl demand callable entry_pre impl pre post p
 (fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select
 Policy Allocator RegionScope WU WS CU CS DU DS LU LS FiniteCalls.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 assert(forall p,access_tree_keeps(fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q))as TreeKeep by(apply exec_certified_allocation_tree_keeps).
 pose proof(@exec_scoped_certified_allocation_tree_preserves_and_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl pre post allocation regions primitive cert keep select write_update call_update du lu code config own_select Policy Allocator RegionScope WU WS CU CS DU DS LU LS)as Results.
 assert(forall p,certified_tree_scoped p ->scoped_observed_tree_correct pred nl demand impl pre post p
 (fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q))as TreeCorrect by(intros p Scoped; exact(proj1(Results p Scoped))).
 assert(forall p,certified_tree_scoped p ->scoped_observed_tree_calls_checker pred nl demand impl pre post p
 (fun tags s n log Q=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select p tags s n log Q))as TreeReady by(intros p Scoped; exact(proj2(Results p Scoped))).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs choose upd];
 intros Ready rho w tags s n log Q final owned protected Context Admission Typed Fin Model Wf Bound Vars Shape Access Keep Run Valid.
 - exact(@exec_scoped_certified_allocation_program_admissions fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update code Policy Allocator RegionScope WU WS CU CS FiniteCalls
 p rho w tags s n log Q final owned protected Context Admission Typed Fin Model Wf Bound Vars Shape Access Keep Run Valid).
 - destruct Ready as[ReadyA ReadyB]; destruct Typed as[TypedA TypedB].
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post a))as CtxA by(eapply observed_context_append_left; exact Context).
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post b))as CtxB by(eapply observed_context_append_right; exact Context).
   assert(observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post a))as AdmA by(eapply observed_admission_append_left; exact Admission).
   assert(observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post b))as AdmB by(eapply observed_admission_append_right; exact Admission).
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select b ts st next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply TreeKeep,Keep).
   split; [eapply(IHa ReadyA); eassumption|]. intros middle Actual.
   destruct(TreeCorrect a ReadyA rho w middle tags s n log Tail final owned protected CtxA Model Wf Bound Va Shape Access TailKeep Run Valid Actual)as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@source_tree_contract_ready_agree b pre post entry_pre impl rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply(IHb ReadyB); [eapply observed_context_agree; [exact(bounded_agreement Vb Agree)|exact CtxB]|
     eapply observed_admission_agree; [exact(bounded_agreement Vb Agree)|exact AdmB]|exact TypedB| |exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
     eapply tagged_tree_finite; [exact FiniteCalls|exact Actual|exact Fin].
 - destruct Ready as[ReadyYes ReadyNo]; destruct Typed as[TypedYes TypedNo].
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post yes))as CtxYes.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post no))as CtxNo.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   assert(observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post yes))as AdmYes.
   { eapply observed_admission_restrict; [|exact Admission]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post no))as AdmNo.
   { eapply observed_admission_restrict; [|exact Admission]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol out)ll Q)
   (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply TreeKeep,Keep|intros st ll; apply TreeKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model pred rho1 w tags owned protected)as Ac1
   by(eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
   assert(map snd tags=h(freeze(output_state answer)))as Sh1 by congruence.
   unfold K in Branch; exists(denote rho1(output_value answer)); split; [exact Eval|].
   destruct(Nat.eq_dec(denote rho1(output_value answer))0)as[Zero|Nonzero].
   + split; [intro H; contradiction|intros _].
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@source_tree_contract_ready_agree no pre post entry_pre impl rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply(IHn ReadyNo); [eapply observed_context_agree; [exact(bounded_agreement Vn Agree)|exact CtxNo]|eapply observed_admission_agree; [exact(bounded_agreement Vn Agree)|exact AdmNo]|exact TypedNo|exact Fin|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@source_tree_contract_ready_agree yes pre post entry_pre impl rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply(IHy ReadyYes); [eapply observed_context_agree; [exact(bounded_agreement Vy Agree)|exact CtxYes]|eapply observed_admission_agree; [exact(bounded_agreement Vy Agree)|exact AdmYes]|exact TypedYes|exact Fin|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
 - eapply(@scoped_observed_scope_admissions fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T(fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body ts st next ll K)impl pre post body callable entry_pre
 DU DS LU LS(TreeKeep body)(TreeCorrect body Ready)(IH Ready)); eassumption.
 - assert(observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post body))as BodyContext.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   assert(observed_admission_context pred nl demand callable entry_pre pre post rho(borrowed_tree_vars pre post body))as BodyAdmission.
   { eapply observed_admission_restrict; [|exact Admission]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bb].
   destruct Access as[seen[Part[Apart Sub]]]. set(stable:=union_perm seen protected).
   assert(subperm seen stable)as SeenStable by(intros x H; left; exact H).
   assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Part))x Own Read)|exact(Apart x Own Private)]).
   assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Part))); right; exact Read|apply Sub,Private]).
   pose proof(@exec_scoped_certified_loop_evidence fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   cert(tagged_keep_consume(config loc s))impl pre post body(fun ts st next ll K=>exec_certified_allocation_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post allocation regions primitive config own_select body ts st next ll K)
   (TreeKeep body)(TreeCorrect body Ready)(TreeReady body Ready)
   (fun r before=>observed_admission_context pred nl demand callable entry_pre pre post r(borrowed_tree_vars pre post body) ->
   finite_world before ->tree_contract_ready entry_pre impl r before body)
   ltac:(intros r r' before Agree Safe Adm F; eapply source_tree_contract_ready_agree; [exact Agree|]; apply Safe;
     [eapply observed_admission_agree; [intros z H; symmetry; apply Agree,H|exact Adm]|exact F])
   ltac:(intros r before ts st next ll K done own private Ctx M W B V Sh Ac KK Step Good Adm F;
     exact(IH Ready r before ts st next ll K done own private Ctx Adm Typed F M W B V Sh Ac KK Step Good))
   rho n tags s w owned seen stable inv g(tagged_keep_body(config loc s))(tagged_modified(config loc s))(tagged_private(config loc s))loc log Q final
   Policy BodyContext Model Wf Bound Shape Part SeenStable OwnedStable StableSub Bi Bg Bb Keep Run Valid)as LoopReady.
   assert(forall count reached,body_prefix(fun r before after=>tagged_tree_runs impl r before body after)rho g w count reached ->finite_world reached)as Finites.
   { intros count reached Prefix; induction Prefix; [exact Fin|eapply tagged_tree_finite; [exact FiniteCalls|exact H1|exact IHPrefix]]. }
   intros count reached Prefix; destruct(LoopReady count reached Prefix)as[Guard ReadyBody]. split; [exact Guard|].
   intros value Eval Nonzero; exact(ReadyBody value Eval Nonzero BodyAdmission(Finites count reached Prefix)).
 - exact I.
Qed.
