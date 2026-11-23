From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedAutomaticExposure.
From HybridQCP Require Import BorrowedSearchedScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedPreparedScope BorrowedDeclaration BorrowedAccessScope DeclarationCPS LexicalStack BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedProgramFrameSound BorrowedScopeFrame BorrowedPreparedScopeFrame.
From HybridQCP Require Import ConditionalEval EvaluationHeapSound BorrowedWriteEffect TaggedSourceTree.
From HybridQCP Require Import BorrowedTree BorrowedScopeCPSFrame.
From HybridQCP Require Import BorrowedTreeSound.

From HybridQCP Require Import ObservedReadPartition ObservedProgramFrameSound TaggedTreePrefixSafety TaggedTreePrefixMachine CallPrefixSafety BorrowedTreeSafety.
From HybridQCPWork Require Import ObservedScope ObservedScopeSafety.
Definition observed_tree_correct pred nl impl pre post p(run:access_tree_executor) :=
 forall rho w after tags s n log Q final owned borrowed,
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post p) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 tagged_tree_runs impl rho w p after ->observed_framed_post pred nl rho n w after borrowed Q.
Definition observed_tree_prefix_checker pred nl machine pre post p(run:access_tree_executor) :=
 forall rho w tags s n log Q final owned borrowed,
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post p) ->finite_world w ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 tagged_tree_prefix_safe machine rho w p.

Theorem exec_observed_tree_preserves_ready fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code impl pre post program_run loop rewrite(ready:tagged_statement->Prop),
 (forall a b,ready(TSequence a b) ->ready a /\ready b) ->
 (forall g a b,ready(TConditional g a b) ->ready a /\ready b) ->
 (forall loc x T body,ready(TLocal loc x T body) ->ready body) ->
 (forall loc inv g body,ready(TWhile loc inv g body) ->ready body) ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 (forall p,access_tree_keeps(program_run p)) ->
 (forall loc inv g body,access_tree_keeps body ->access_tree_keeps(loop loc inv g body)) ->
 (forall loc lhs rhs select upd,access_tree_keeps(rewrite loc lhs rhs select upd)) ->
 (forall p,ready(TProgram p) ->observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post(TProgram p)(program_run p)) ->
 (forall loc inv g body run,ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post body run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post(TWhile loc inv g body)(loop loc inv g run)) ->
 (forall loc lhs rhs select upd,ready(TRewrite loc lhs rhs select upd) ->observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post(TRewrite loc lhs rhs select upd)(rewrite loc lhs rhs select upd)) ->
 forall p,ready p ->observed_tree_correct(recursive_read_predicates canonical table nl)nl impl pre post p
 (fun tags s n log Q=>exec_borrowed_tree fuel(recursive_read_predicates canonical table nl)check table du lu code program_run loop rewrite p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code impl pre post program_run loop rewrite ready ReadySeq ReadyIf ReadyLocal ReadyWhile DU DS LU LS ProgramKeep LoopKeep RewriteKeep Program Loop Rewrite.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 assert(forall p,access_tree_keeps(fun tags s n log Q=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite p tags s n log Q))as TreeKeep
 by(apply exec_borrowed_tree_keeps; assumption).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros Ready rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 - eapply Program; eassumption.
 - destruct(ReadySeq a b Ready)as[ReadyA ReadyB].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   inversion Actual; subst.
   destruct(IHa ReadyA rho w middle tags s n log
     (fun tags1 n1 s1 ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite b tags1 s1 n1 ll Q)final owned borrowed
     Model Wf Bound Va Shape Access
     ltac:(intros tags1 n1 s1 ll; apply TreeKeep,Keep)Run Valid ltac:(eassumption))
    as[First Effect1].
   destruct First as(rho1 & n1 & s1 & tags1 & owned1 & ll & lf & Agree & Le & M1 & W1 & B1 & S1 & A1 & Step & Vl & Vf);
   assert(tagged_tree_runs impl rho1 middle b after)as Rb1 by
     (eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vb Agree)]);
   destruct(IHb ReadyB rho1 middle after tags1 s1 n1 ll Q lf owned1 borrowed M1 W1 B1
   (@below_mono n n1 _ Le Vb)S1 A1 Keep Step Vf Rb1)as[Post Effect2].
   split; [eapply observed_program_post_weaken; eassumption|eapply protected_effect_compose; eassumption].
 - destruct(ReadyIf guard yes no Ready)as[ReadyYes ReadyNo].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   cbn[exec_borrowed_tree]in Run.
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
    (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol out)ll Q)
    (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol out)ll Q)(output_log out))in *.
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
       (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol evaluated)ll Q)
       (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 Truth
       ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)
       as[lf[Step[Good ModelBranch]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply(IHy ReadyYes); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vy)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vy Agree)].
   + match goal with E:cevaluates rho w guard 0|-_=>
     assert(denote rho1(output_value evaluated)=0)as Value by(eapply cevaluates_deterministic; [exact Eval|exact E])end.
     assert(~prop_meaning(truthy(output_value evaluated))rho1)as FalseGuard by(cbn; tauto).
     destruct(@branch_false_sound pred nl rho1(output_state evaluated)w check(truthy(output_value evaluated))
       (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol evaluated)ll Q)
       (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol evaluated)ll Q)
       (output_log evaluated)done Sound M1 FalseGuard Branch BranchValid)
       as[before[lf[Step[Good ModelBranch]]]].
     eapply observed_framed_post_weaken; [exact Agree|exact Le|].
     eapply(IHn ReadyNo); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol evaluated)_ Le Vn)|exact S1|exact A1|exact Keep|exact Step|exact Good|].
     eapply borrowed_tree_runs_agree; [eassumption|exact(bounded_agreement Vn Agree)].
 - pose proof(ReadyLocal loc x T body Ready)as ReadyBody.
   cbn[exec_borrowed_tree]in Run; inversion Actual; subst.
   eapply(@observed_scope_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   du lu code loc x T
   (fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite body ts st next ll K)
   (fun r before after=>tagged_tree_runs impl r before body after)(borrowed_tree_vars pre post body)
   DU DS LU LS (TreeKeep body)).
   + intros; eapply borrowed_tree_runs_agree; eassumption.
   + exact(IH ReadyBody).
   + exact Model.
   + exact Wf.
   + exact Bound.
   + exact Vars.
   + exact Shape.
   + exact Access.
   + exact Keep.
   + exact Run.
   + exact Valid.
   + eassumption.
   + eassumption.
   + eassumption.
 - eapply Loop; [exact Ready|apply TreeKeep|exact(IH(ReadyWhile loc inv g body Ready))|exact Model|exact Wf|exact Bound|exact Vars|exact Shape|exact Access|exact Keep|exact Run|exact Valid|exact Actual].
 - eapply Rewrite; eassumption.
Qed.

From HybridQCP Require Import CallPrefixSafety FiniteExecution TaggedTreePrefixSafety TaggedTreePrefixMachine StructuredProgram.
From HybridQCP Require Import BorrowedTreeSafety BorrowedScopeSafety.

Theorem exec_observed_tree_prefix_safe_ready fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code machine pre post program_run loop rewrite(ready:tagged_statement->Prop),
 (forall a b,ready(TSequence a b) ->ready a /\ready b) ->
 (forall g a b,ready(TConditional g a b) ->ready a /\ready b) ->
 (forall loc x T body,ready(TLocal loc x T body) ->ready body) ->
 (forall loc inv g body,ready(TWhile loc inv g body) ->ready body) ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 (forall p,access_tree_keeps(program_run p)) ->
 (forall loc inv g body,access_tree_keeps body ->access_tree_keeps(loop loc inv g body)) ->
 (forall loc lhs rhs select upd,access_tree_keeps(rewrite loc lhs rhs select upd)) ->
 (forall p,ready(TProgram p) ->observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TProgram p)(program_run p)) ->
 (forall loc inv g body run,ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post body run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TWhile loc inv g body)(loop loc inv g run)) ->
 (forall loc lhs rhs select upd,ready(TRewrite loc lhs rhs select upd) ->observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TRewrite loc lhs rhs select upd)(rewrite loc lhs rhs select upd)) ->
 (forall p,ready(TProgram p) ->observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post(TProgram p)(program_run p)) ->
 (forall loc inv g body run,ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post body run ->
 observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post body run ->
 observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post(TWhile loc inv g body)(loop loc inv g run)) ->
 forall p,ready p ->observed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post p
 (fun tags s n log Q=>exec_borrowed_tree fuel(recursive_read_predicates canonical table nl)check table du lu code program_run loop rewrite p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code machine pre post program_run loop rewrite ready ReadySeq ReadyIf ReadyLocal ReadyWhile
 DU DS LU LS FiniteCalls ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect ProgramSafe LoopSafe.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 pose proof(@exec_observed_tree_preserves_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code(machine_returns machine)pre post program_run loop rewrite ready ReadySeq ReadyIf ReadyLocal ReadyWhile DU DS LU LS ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect)as TreeCorrect.
 assert(forall p,access_tree_keeps(fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite p ts st next ll K))as TreeKeep
 by(apply exec_borrowed_tree_keeps; assumption).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros Ready rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Run Valid.
 - eapply ProgramSafe; eassumption.
 - destruct(ReadySeq a b Ready)as[ReadyA ReadyB].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite b ts st next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply TreeKeep,Keep).
   split; [eapply(IHa ReadyA); eassumption|]. intros middle Actual.
   destruct(TreeCorrect a ReadyA rho w middle tags s n log Tail final owned borrowed Model Wf Bound Va Shape Access TailKeep Run Valid Actual)as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@borrowed_tree_prefix_safe_agree b pre post machine rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply(IHb ReadyB); [exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)| |exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
     eapply tagged_tree_finite; [exact FiniteCalls|exact Actual|exact Fin].
 - destruct(ReadyIf guard yes no Ready)as[ReadyYes ReadyNo].
   cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol out)ll Q)
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol out)ll Q)(output_log out))in *.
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
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 FalseGuard Branch BranchValid)as[before[lf[Step[Good ModelBranch]]]].
     eapply(@borrowed_tree_prefix_safe_agree no pre post machine rho1 rho w).
     * intros z H; apply Agree,Vn,H.
     * eapply(IHn ReadyNo); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@borrowed_tree_prefix_safe_agree yes pre post machine rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply(IHy ReadyYes); [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
 - pose proof(ReadyLocal loc x T body Ready)as ReadyBody.
   eapply(@observed_scope_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T
 (fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite body ts st next ll K)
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
 - eapply LoopSafe; [exact Ready|apply TreeKeep|exact(TreeCorrect body(ReadyWhile loc inv g body Ready))|exact(IH(ReadyWhile loc inv g body Ready))|exact Model|exact Wf|exact Bound|exact Vars|exact Fin|exact Shape|exact Access|exact Keep|exact Run|exact Valid].
 - exact I.
Qed.
