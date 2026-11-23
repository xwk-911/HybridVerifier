From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders ProgramExec SourceCall ResourceRewrite ContractInstantiation DeclarationCPS ScopeExitCPS
 ReadSourceAssertions ReadPredicateDeclarations TaggedHeapPartition TaggedSourceTree BorrowedProgram BorrowedSourceProgramSound.
From HybridQCP Require Import BorrowedScopeCPSFrame.
Import ListNotations.
Set Implicit Arguments.
Definition access_tree_executor :=tagged_resources->state->nat->list hybrid_vc->access_continuation->bool*list hybrid_vc.
Definition access_loop_executor :=nat->read_formula->cexpr->access_tree_executor->access_tree_executor.
Definition access_rewrite_executor :=nat->qformula->qformula->plan_selector->rewrite_updater->access_tree_executor.
Definition access_tree_keeps(run:access_tree_executor) :=forall tags s n log Q,
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(run tags s n log Q)).
Fixpoint borrowed_tree_vars pre post p :=match p with
 |TProgram p=>source_access_program_vars pre post p
 |TSequence a b=>borrowed_tree_vars pre post a++borrowed_tree_vars pre post b
 |TConditional g a b=>cexpr_vars g++borrowed_tree_vars pre post a++borrowed_tree_vars pre post b
 |TLocal _ _ _ body=>borrowed_tree_vars pre post body
 |TWhile _ inv g body=>read_formula_vars inv++cexpr_vars g++borrowed_tree_vars pre post body
 |TRewrite _ lhs rhs _ _=>qformula_vars lhs++qformula_vars rhs end.
Fixpoint exec_borrowed_tree fuel pred check table du lu code
 (program_run:program->access_tree_executor)(loop:access_loop_executor)(rewrite:access_rewrite_executor)
 p tags s n log(Q:access_continuation) :=match p with
 |TProgram p=>program_run p tags s n log Q
 |TSequence a b=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite a tags s n log
   (fun ts next st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite b ts st next ll Q)
 |TConditional g a b=>ceval Executing check s g n log(fun out=>BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite a tags st(next_symbol out)ll Q)
   (fun st ll=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite b tags st(next_symbol out)ll Q)(output_log out))
 |TLocal loc x T body=>borrowed_scope_cps fuel pred check table du lu code loc x T tags s n log
   (fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite body ts st next ll K)Q
 |TWhile loc inv g body=>loop loc inv g
   (fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite body ts st next ll K)tags s n log Q
 |TRewrite loc lhs rhs select upd=>rewrite loc lhs rhs select upd tags s n log Q end.
Theorem exec_borrowed_tree_keeps fuel pred check table du lu code program_run loop rewrite :
 (forall p,access_tree_keeps(program_run p)) ->
 (forall loc inv g body,access_tree_keeps body ->access_tree_keeps(loop loc inv g body)) ->
 (forall loc lhs rhs select upd,access_tree_keeps(rewrite loc lhs rhs select upd)) ->
 forall p,access_tree_keeps(fun ts st next ll K=>exec_borrowed_tree fuel pred check table du lu code program_run loop rewrite p ts st next ll K).
Proof.
 intros Program Loop Rewrite; induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
 intros tags s n log Q Keep v Member; cbn.
 - apply Program; assumption.
 - apply IHa; [intros ts next st ll; apply IHb,Keep|exact Member].
 - apply ceval_keeps_log; [|exact Member]. intros out u Hu; apply branch_keeps_log;
   [intros st ll; apply IHa,Keep|intros st ll; apply IHb,Keep|exact Hu].
 - apply borrowed_scope_keeps; [exact IH|exact Keep|exact Member].
 - apply Loop; [exact IH|exact Keep|exact Member].
 - apply Rewrite; assumption.
Qed.
Lemma borrowed_tree_runs_agree pre post impl rho rho' w p after :tagged_tree_runs impl rho w p after ->
 agree_on(borrowed_tree_vars pre post p)rho rho' ->tagged_tree_runs impl rho' w p after.
Proof.
 intro Run; induction Run; intro Agree; cbn in Agree.
 - constructor; eapply source_access_program_runs_agree; eauto.
 - econstructor; [apply IHRun1|apply IHRun2]; intros z Member; apply Agree,in_or_app; auto.
 - eapply TR_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun]; intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply TR_false; [eapply cevaluates_agree; [|exact H]|apply IHRun]; intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
 - econstructor; eauto.
 - constructor; eapply cevaluates_agree; [|exact H]. intros z Member; apply Agree; repeat rewrite in_app_iff; auto.
 - eapply TR_while_true; [eapply cevaluates_agree; [|exact H]|exact H0|apply IHRun1|apply IHRun2];
   intros z Member; apply Agree; cbn in Member; repeat rewrite in_app_iff in *; tauto.
 - constructor.
Qed.
