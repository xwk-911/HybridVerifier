From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 AssignmentCPS ProgramExec TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
Import ListNotations.
Set Implicit Arguments.
Definition access_continuation :=tagged_resources->nat->continuation.
Definition access_assignment_executor :=nat->lvalue->cexpr->nat->tagged_resources->state->nat->list hybrid_vc->access_continuation->bool*list hybrid_vc.
Definition access_call_executor :=nat->nat->list cexpr->nat->nat->tagged_resources->state->nat->list hybrid_vc->access_continuation->bool*list hybrid_vc.
(* Both leaf executors remain explicit: no call constructor is dropped or
   treated as a successful no-op. Their semantic obligations are separate. *)
Fixpoint exec_access_program check(assign:access_assignment_executor)(call:access_call_executor)tags s p n log(Q:access_continuation) :=match p with
 |PSkip=>Q tags n s log
 |PAssign loc lhs rhs T=>assign loc lhs rhs T tags s n log Q
 |PCall loc fn args x T=>call loc fn args x T tags s n log Q
 |PSeq a b=>exec_access_program check assign call tags s a n log
   (fun tags1 n1 s1 ll=>exec_access_program check assign call tags1 s1 b n1 ll Q)
 |PIf guard yes no=>ceval Executing check s guard n log(fun out=>
   BranchCPS.branch check(output_state out)(truthy(output_value out))
   (fun st ll=>exec_access_program check assign call tags st yes(next_symbol out)ll Q)
   (fun st ll=>exec_access_program check assign call tags st no(next_symbol out)ll Q)(output_log out))
 end.
Definition access_assignment_keeps(assign:access_assignment_executor) :=forall loc lhs rhs T tags s n log Q,
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(assign loc lhs rhs T tags s n log Q)).
Definition access_call_keeps(call:access_call_executor) :=forall loc fn args x T tags s n log Q,
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->In v(snd(call loc fn args x T tags s n log Q)).
Theorem exec_access_program_keeps check assign call :access_assignment_keeps assign ->access_call_keeps call ->
 forall p tags s n log Q,(forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_access_program check assign call tags s p n log Q)).
Proof.
 intros Assign Call; induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|guard yes IHy no IHn];
 intros tags s n log Q Keep v Member; cbn.
 - apply Keep,Member.
 - apply Assign; assumption.
 - apply Call; assumption.
 - apply IHa; [intros tags1 n1 s1 ll; apply IHb,Keep|exact Member].
 - apply ceval_keeps_log; [|exact Member]; intros out u Hu.
   apply branch_keeps_log; [intros st ll; apply IHy,Keep|intros st ll; apply IHn,Keep|exact Hu].
Qed.
Definition access_program_post pred nl rho n after borrowed(Q:access_continuation) :=
 exists rho' next out tags owned ll lf,
 agrees_below n rho rho' /\n<=next /\models pred nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 map snd tags=h(freeze out) /\tagged_access_model pred rho' after tags owned borrowed /\
 Q tags next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Lemma access_program_post_weaken pred nl rho rho1 n n1 after borrowed Q :
 agrees_below n rho rho1 ->n<=n1 ->access_program_post pred nl rho1 n1 after borrowed Q ->
 access_program_post pred nl rho n after borrowed Q.
Proof.
 intros Agree Le(rho2 & next & out & tags & owned & ll & lf & A2 & L2 & Rest).
 exists rho2,next,out,tags,owned,ll,lf; split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(Agree x Lt)|].
 split; [lia|exact Rest].
Qed.
