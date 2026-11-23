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

Lemma source_access_prefix_safe_agree p :forall pre post machine rho rho' w,
 agree_on(source_access_program_vars pre post p)rho rho' ->
 program_prefix_safe machine rho w p ->program_prefix_safe machine rho' w p.
Proof.
 induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|g a IHa b IHb];
 intros pre post machine rho rho' w Agree Safe; cbn in Agree,Safe|-*.
 - exact I.
 - destruct Safe as[after Actual]; exists after; eapply assignment_agree; eassumption.
 - destruct Safe as(values & address & Args & Address & CallSafe); exists values,address; split; [|auto].
   eapply arguments_evaluate_agree; [|exact Args]. intros z H; apply Agree,in_or_app; auto.
 - destruct Safe as[A B]; split.
   + eapply(IHa pre post machine rho rho' w); [intros z H; apply Agree,in_or_app; auto|exact A].
   + intros middle Actual; eapply(IHb pre post machine rho rho' middle); [intros z H; apply Agree,in_or_app; auto|apply B].
     eapply(@source_access_program_runs_agree pre post(machine_returns machine)rho' rho w a middle); [exact Actual|]. intros z H; symmetry; apply Agree,in_or_app; auto.
 - destruct Safe as[value[Eval[Yes No]]]; exists value; split.
   + eapply cevaluates_agree; [|exact Eval]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
   + split; intro Enabled; [eapply(IHa pre post machine rho rho' w)|eapply(IHb pre post machine rho rho' w)];
     try(intros z H; apply Agree; repeat rewrite in_app_iff; auto); auto.
Qed.

(* Callee safety is a separate, explicit external/recursive-entry obligation.
   No assumption requires a return or bounds the number of internal steps. *)
Theorem exec_borrowed_program_prefix_safe fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 forall p rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_prefix_safe machine rho w p.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update code
 Policy Contracts CalleeSafe WU WS CU CS.
 assert(forall p,access_tree_keeps(fun ts st next ll K=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post ts st p next ll K))as ProgramKeep.
 { intros p ts st next ll K KeepK v H; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply borrowed_access_call_keeps|exact KeepK|exact H]. }
 induction p as[|loc lhs rhs T|loc fn es x T|a IHa b IHb|guard yes IHy no IHn];
 intros rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid.
 - exact I.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
   destruct(@exec_restored_assignment_sound fuel canonical check table nl demand checker write_update code loc tags s w lhs rhs T n log Q final rho owned borrowed
   Checker Canonical Sound Local Demand Accepted Coverage WU WS Model Wf Bound Shape Access Lhs Rhs Keep Run Valid)
   as(rho1 & next & out & after & ll & lf & out_tags & Agree & Le & Actual & More).
   exists after; exact Actual.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Spec]; apply below_app in Spec as[Pre Post].
   destruct(@exec_borrowed_source_call_partial_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rho s w loc fn es x T n(pre fn)(post fn)cert keep(select fn)call_update code(machine_returns machine)tags owned borrowed log Q final
   Policy(Contracts fn)CU CS Model Wf Bound Expr Pre Post Shape Access Keep Run Valid)
   as(values & address & Args & Address & Supported & Returns).
   exists values,address; split; [exact Args|]. split; [exact Address|]. apply writeback_machine_safe.
   + destruct Supported as[support[Sub Meaning]]; exact(CalleeSafe fn rho values w support Sub Meaning).
   + intros value middle Actual; destruct(Returns value middle Actual)as(rho1 & next & out & written & out_tags & new_owned & ll & lf & Agree & Le & Write & More).
     exists written; exact Write.
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post ts st b next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply ProgramKeep,Keep).
   split; [eapply IHa; eassumption|]. intros middle Actual.
   destruct(@exec_borrowed_program_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   (machine_returns machine)pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS
   a rho w middle tags s n log Tail final owned borrowed Model Wf Bound Va Shape Access TailKeep Run Valid Actual)
   as(rho1 & next & out & out_tags & next_owned & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@source_access_prefix_safe_agree b pre post machine rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply IHb; [exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
 - cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol out)ll Q)
   (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply ProgramKeep,Keep|intros st ll; apply ProgramKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
   Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed)as Ac1
   by(eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
   assert(map snd tags=h(freeze(output_state answer)))as Sh1 by congruence.
   unfold K in Branch.
   exists(denote rho1(output_value answer)); split; [exact Eval|].
   destruct(Nat.eq_dec(denote rho1(output_value answer))0)as[Zero|Nonzero].
   + split; [intro H; contradiction|intros _].
     assert(~prop_meaning(truthy(output_value answer))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@source_access_prefix_safe_agree no pre post machine rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply IHn; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound(recursive_read_predicates canonical table nl)nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st yes(next_symbol answer)ll Q)
     (fun st ll=>exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags st no(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply ProgramKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@source_access_prefix_safe_agree yes pre post machine rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply IHy; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
Qed.

Theorem exec_borrowed_program_operational_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(machine:call_machine)pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand(machine_returns machine)fn(pre fn)(post fn)) ->
 (forall fn rho values before support,subperm support(wperm before) ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before(pre fn)support ->
 machine_call_safe machine fn values before) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call(machine_returns machine))call_update ->call_updater_scoped call_update ->
 forall p rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 machine_call_safe(program_operational_machine machine rho p)0[]w /\
 forall after,program_runs(machine_returns machine)rho w p after ->
 framed_access_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage machine pre post cert keep select write_update call_update code
 Policy Contracts CalleeSafe WU WS CU CS p rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid.
 split.
 - apply program_prefix_safe_operational.
   exact(@exec_borrowed_program_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   machine pre post cert keep select write_update call_update code Policy Contracts CalleeSafe WU WS CU CS
   p rho w tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid).
 - intros after Actual.
   exact(@exec_borrowed_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   (machine_returns machine)pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS
   p rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual).
Qed.
