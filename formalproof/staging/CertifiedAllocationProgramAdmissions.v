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
(* Callee safety is a separate, explicit external/recursive-entry obligation.
   No assumption requires a return or bounds the number of internal steps. *)
From HybridQCP Require Import DeclarationCPS ProgramContractReady FiniteExecution ScopedObservedSourceCall ScopedObservedProgram ObservedContractValuation.
From HybridQCP Require Import DeclaredCallArguments ObservedAdmissionContext ScopedContractReadyAgreement.
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import ScopedAllocatorObservedSourceCall AllocatorObservedProgram AllocatorObservedProgramReadiness CertifiedAllocationRegions CertifiedAllocatorObservedTree AllocatorObservedTreePreservation.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall CertifiedAllocationProgram CertifiedAllocationProgramReadiness CertifiedAllocationTree CertifiedAllocationTreePreservation.
Theorem exec_scoped_certified_allocation_program_admissions fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post allocation regions primitive cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 functions_preserve_finiteness impl ->
 forall p rho w tags s n log Q final owned borrowed,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post p) ->
 observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(source_access_program_vars pre post p) ->
 program_calls_declared callable p ->finite_world w ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_contract_ready entry_pre impl rho w p.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl callable entry_pre pre post allocation regions primitive cert keep select write_update call_update code
 Policy Allocator RegionScope WU WS CU CS FiniteCalls.
 assert(forall p,access_tree_keeps(fun ts st next ll K=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive ts st p next ll K))as ProgramKeep.
 { intros p ts st next ll K KeepK v H; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply certified_allocation_access_call_keeps|exact KeepK|exact H]. }
 induction p as[|loc lhs rhs T|loc fn es x T|a IHa b IHb|guard yes IHy no IHn];
 intros rho w tags s n log Q final owned borrowed Context Admission Typed Fin Model Wf Bound Vars Shape Access Keep Run Valid.
 - exact I.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
   destruct(@exec_observed_assignment_sound fuel canonical check table nl demand checker write_update code loc tags s w lhs rhs T n log Q final rho owned borrowed
   Checker Canonical Sound Local Demand Accepted Coverage WU WS Model Wf Bound Shape Access Lhs Rhs Keep Run Valid)
   as(rho1 & next & out & after & ll & lf & out_tags & Agree & Le & Actual & More).
   exists after; exact Actual.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Spec]; apply below_app in Spec as[Pre Post].
   destruct(@exec_certified_allocation_source_call_at_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rho s w loc fn es x T n(pre fn)(post fn)(allocation fn)(regions fn)(primitive fn) cert keep(select fn)call_update code impl tags owned borrowed log Q final
   Policy(Allocator fn)(RegionScope fn)ltac:(apply Context; intros z H; cbn; apply in_or_app; right; exact H)CU CS Model Wf Bound Expr Pre Post Shape Access Keep Run Valid)
   as(values & address & Args & Address & Supported & Returns).
   exists values,address; split; [exact Args|]. split; [exact Address|]. split.
   + destruct Supported as[support[Sub Meaning]].
     eapply(Admission fn(length es)); [exact Typed| | |exact Fin|exact Sub|exact Meaning].
     * intros z H; cbn; apply in_or_app; right; exact H.
     * symmetry; eapply Forall2_length; exact Args.
   + intros value middle Actual; destruct(Returns value middle Actual)as(rho1 & next & out & written & out_tags & new_owned & ll & lf & Agree & Le & Write & More).
     exists written; exact Write.
 - destruct Typed as[TypedA TypedB].
   assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post a))as CtxA by(eapply observed_context_append_left; exact Context).
   assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post b))as CtxB by(eapply observed_context_append_right; exact Context).
   assert(observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(source_access_program_vars pre post a))as AdmA by(eapply observed_admission_append_left; exact Admission).
   assert(observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(source_access_program_vars pre post b))as AdmB by(eapply observed_admission_append_right; exact Admission).
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive ts st b next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply ProgramKeep,Keep).
   split; [eapply IHa; eassumption|]. intros middle Actual.
   destruct(@exec_scoped_certified_allocation_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   impl pre post allocation regions primitive cert keep select write_update call_update code Policy Allocator RegionScope WU WS CU CS
   a rho w middle tags s n log Tail final owned borrowed CtxA Model Wf Bound Va Shape Access TailKeep Run Valid Actual)
   as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & next_owned & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@source_program_contract_ready_agree b pre post entry_pre impl rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply IHb; [eapply observed_context_agree; [exact(bounded_agreement Vb Agree)|exact CtxB]|
     eapply observed_admission_agree; [exact(bounded_agreement Vb Agree)|exact AdmB]|exact TypedB|
     eapply program_preserves_finiteness; [exact FiniteCalls|exact Actual|exact Fin]|exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
 - destruct Typed as[TypedYes TypedNo].
   assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post yes))as CtxYes.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post no))as CtxNo.
   { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   assert(observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(source_access_program_vars pre post yes))as AdmYes.
   { eapply observed_admission_restrict; [|exact Admission]. intros z H; cbn; apply in_or_app; right; apply in_or_app; left; exact H. }
   assert(observed_admission_context(recursive_read_predicates canonical table nl)nl demand callable entry_pre pre post rho(source_access_program_vars pre post no))as AdmNo.
   { eapply observed_admission_restrict; [|exact Admission]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st yes(next_symbol out)ll Q)
   (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st no(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply ProgramKeep,Keep|intros st ll; apply ProgramKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
   Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(observed_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed)as Ac1
   by(eapply observed_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
   assert(map snd tags=h(freeze(output_state answer)))as Sh1 by congruence.
   unfold K in Branch.
   exists(denote rho1(output_value answer)); split; [exact Eval|].
   destruct(Nat.eq_dec(denote rho1(output_value answer))0)as[Zero|Nonzero].
   + split; [intro H; contradiction|intros _].
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@source_program_contract_ready_agree no pre post entry_pre impl rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply IHn; [eapply observed_context_agree; [exact(bounded_agreement Vn Agree)|exact CtxNo]|eapply observed_admission_agree; [exact(bounded_agreement Vn Agree)|exact AdmNo]|exact TypedNo|exact Fin|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply ProgramKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@source_program_contract_ready_agree yes pre post entry_pre impl rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply IHy; [eapply observed_context_agree; [exact(bounded_agreement Vy Agree)|exact CtxYes]|eapply observed_admission_agree; [exact(bounded_agreement Vy Agree)|exact AdmYes]|exact TypedYes|exact Fin|exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
Qed.

