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
From HybridQCP Require Import FiniteExecution StructuredProgram TaggedSourceTree RecursiveLoopPrefixes BorrowedTreeSound CallPrefixSafety BorrowedPrefixSafety TaggedTreePrefixSafety TaggedTreePrefixMachine.
From HybridQCP Require Import BorrowedScopeSafety.

Lemma borrowed_tree_prefix_safe_agree p :forall pre post machine rho rho' w,
 agree_on(borrowed_tree_vars pre post p)rho rho' ->tagged_tree_prefix_safe machine rho w p ->tagged_tree_prefix_safe machine rho' w p.
Proof.
 induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros pre post machine rho rho' w Agree Safe; cbn in Agree,Safe|-*.
 - eapply(@source_access_prefix_safe_agree p pre post machine rho rho' w); eassumption.
 - destruct Safe as[A B]; split.
   + apply(IHa pre post machine rho rho' w); [intros z H; apply Agree,in_or_app; auto|exact A].
   + intros middle Actual; apply(IHb pre post machine rho rho' middle); [intros z H; apply Agree,in_or_app; auto|].
     apply B; eapply(@borrowed_tree_runs_agree pre post(machine_returns machine)rho' rho); [exact Actual|].
     intros z H; symmetry; apply Agree,in_or_app; auto.
 - destruct Safe as[value[Eval[Yes No]]]; exists value; split.
   + eapply cevaluates_agree; [|exact Eval]. intros z H; apply Agree; repeat rewrite in_app_iff; auto.
   + split; intro Enabled; [apply(IHa pre post machine rho rho' w)|apply(IHb pre post machine rho rho' w)];
     try(intros z H; apply Agree; repeat rewrite in_app_iff; auto); auto.
 - destruct Safe as[Exists All]; split; [exact Exists|]. intros address entered Declare.
   destruct(All address entered Declare)as[Body Release]; split.
   + eapply(IH pre post machine rho rho' entered); eassumption.
   + intros middle Actual; apply Release; eapply(@borrowed_tree_runs_agree pre post(machine_returns machine)rho' rho); [exact Actual|].
     intros z H; symmetry; apply Agree,H.
 - intros count reached Prefix.
   assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
   assert(agree_on(borrowed_tree_vars pre post body)rho rho')as Ab by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
   assert(body_prefix(fun r w after=>tagged_tree_runs(machine_returns machine)r w body after)rho g w count reached)as Original.
   { eapply body_prefix_agree; [|intros z H; symmetry; apply Ag,H|exact Prefix].
     intros before after Actual; eapply(@borrowed_tree_runs_agree pre post(machine_returns machine)rho' rho);
     [exact Actual|intros z H; symmetry; apply Ab,H]. }
   destruct(Safe count reached Original)as[[guardValue Eval]Body]; split.
   + exists guardValue; eapply cevaluates_agree; eassumption.
   + intros value Eval1 Nonzero; apply(IH pre post machine rho rho' reached Ab),Body with(v:=value); [|exact Nonzero].
     eapply cevaluates_agree; [intros z H; symmetry; apply Ag,H|exact Eval1].
 - exact I.
Qed.
Definition borrowed_tree_prefix_checker pred nl machine pre post p(run:access_tree_executor) :=
 forall rho w tags s n log Q final owned borrowed,
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post p) ->finite_world w ->
 map snd tags=h(freeze s) ->tagged_access_model pred rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 tagged_tree_prefix_safe machine rho w p.

Theorem exec_borrowed_tree_prefix_safe fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 forall du lu code machine pre post program_run loop rewrite,
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 functions_preserve_finiteness(machine_returns machine) ->
 (forall p,access_tree_keeps(program_run p)) ->
 (forall loc inv g body,access_tree_keeps body ->access_tree_keeps(loop loc inv g body)) ->
 (forall loc lhs rhs select upd,access_tree_keeps(rewrite loc lhs rhs select upd)) ->
 (forall p,borrowed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TProgram p)(program_run p)) ->
 (forall loc inv g body run,access_tree_keeps run ->
 borrowed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post body run ->
 borrowed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TWhile loc inv g body)(loop loc inv g run)) ->
 (forall loc lhs rhs select upd,borrowed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post(TRewrite loc lhs rhs select upd)(rewrite loc lhs rhs select upd)) ->
 (forall p,borrowed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post(TProgram p)(program_run p)) ->
 (forall loc inv g body run,access_tree_keeps run ->
 borrowed_tree_correct(recursive_read_predicates canonical table nl)nl(machine_returns machine)pre post body run ->
 borrowed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post body run ->
 borrowed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post(TWhile loc inv g body)(loop loc inv g run)) ->
 forall p,borrowed_tree_prefix_checker(recursive_read_predicates canonical table nl)nl machine pre post p
 (fun tags s n log Q=>exec_borrowed_tree fuel(recursive_read_predicates canonical table nl)check table du lu code program_run loop rewrite p tags s n log Q).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage du lu code machine pre post program_run loop rewrite
 DU DS LU LS FiniteCalls ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect ProgramSafe LoopSafe.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 pose proof(@exec_borrowed_tree_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code(machine_returns machine)pre post program_run loop rewrite DU DS LU LS ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect)as TreeCorrect.
 assert(forall p,access_tree_keeps(fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite p ts st next ll K))as TreeKeep
 by(apply exec_borrowed_tree_keeps; assumption).
 induction p as[p|a IHa b IHb|guard yes IHy no IHn|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros rho w tags s n log Q final owned borrowed Model Wf Bound Vars Fin Shape Access Keep Run Valid.
 - eapply ProgramSafe; eassumption.
 - cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Va Vb].
   set(Tail:=fun ts next st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite b ts st next ll Q).
   assert(forall ts next,preserves_log(Tail ts next))as TailKeep by(intros ts next st ll; apply TreeKeep,Keep).
   split; [eapply IHa; eassumption|]. intros middle Actual.
   destruct(TreeCorrect a rho w middle tags s n log Tail final owned borrowed Model Wf Bound Va Shape Access TailKeep Run Valid Actual)as[Post Effect].
   destruct Post as(rho1 & next & out & out_tags & remaining & ll & lf & Agree & Le & M1 & W1 & B1 & Sh1 & Ac1 & Step & Vl & Vf).
   eapply(@borrowed_tree_prefix_safe_agree b pre post machine rho1 rho middle).
   + intros z H; apply Agree,Vb,H.
   + eapply IHb; [exact M1|exact W1|exact B1|exact(@below_mono n next _ Le Vb)| |exact Sh1|exact Ac1|exact Keep|exact Step|exact Vf].
     eapply tagged_tree_finite; [exact FiniteCalls|exact Actual|exact Fin].
 - cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Vg Vbranches]; apply below_app in Vbranches as[Vy Vn].
   set(K:=fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol out)ll Q)
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol out)ll Q)(output_log out))in *.
   assert(kont_keeps_log K)as KK.
   { intros out v H; apply branch_keeps_log; [intros st ll; apply TreeKeep,Keep|intros st ll; apply TreeKeep,Keep|exact H]. }
   destruct(@ceval_sound_same_heap_wf guard pred nl rho Executing check s w n log K final Sound Model Wf Bound Vg ltac:(discriminate)KK Run Valid)
   as(rho1 & answer & done & Agree & Le & B1 & ValueBound & M1 & W1 & Eval & Branch & BranchValid & Heap).
   assert(tagged_access_model pred rho1 w tags owned borrowed)as Ac1
   by(eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact Agree|exact Access]).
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
     * eapply IHn; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vn)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
   + split; [intros _|intro H; contradiction].
     destruct(@branch_true_sound pred nl rho1(output_state answer)w check(truthy(output_value answer))
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite yes tags st(next_symbol answer)ll Q)
     (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite no tags st(next_symbol answer)ll Q)
     (output_log answer)done Sound M1 Nonzero ltac:(intros st ll; apply TreeKeep,Keep)Branch BranchValid)as[lf[Step[Good ModelBranch]]].
     eapply(@borrowed_tree_prefix_safe_agree yes pre post machine rho1 rho w).
     * intros z H; apply Agree,Vy,H.
     * eapply IHy; [exact ModelBranch|exact W1|apply assume_bounded; [exact B1|apply truthy_bounded,ValueBound]|
       exact(@below_mono n(next_symbol answer)_ Le Vy)|exact Fin|exact Sh1|exact Ac1|exact Keep|exact Step|exact Good].
 - eapply(@borrowed_scope_prefix_safe fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code loc x T
 (fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite body ts st next ll K)
 (fun r before after=>tagged_tree_runs(machine_returns machine)r before body after)(borrowed_tree_vars pre post body)
 (fun r before=>tagged_tree_prefix_safe machine r before body)DU DS LU LS(TreeKeep body)).
   + intros; eapply borrowed_tree_runs_agree; eassumption.
   + intros; eapply borrowed_tree_prefix_safe_agree; eassumption.
   + exact(TreeCorrect body).
   + exact IH.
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
 - eapply LoopSafe; [apply TreeKeep|exact(TreeCorrect body)|exact IH|exact Model|exact Wf|exact Bound|exact Vars|exact Fin|exact Shape|exact Access|exact Keep|exact Run|exact Valid].
 - exact I.
Qed.
