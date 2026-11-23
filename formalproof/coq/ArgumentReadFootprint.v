From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 ProductionBinders QuantifiedSupport BoundReadExpressions ReadArguments ExpressionReadFootprint ControlReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Definition bound_reads rho env w e value reads :=exists resolved,
 resolve_bound_expr env e=Some resolved /\control_reads rho w resolved value reads.
Inductive argument_reads rho env w :list bound_expr->list nat->list nat->Prop :=
| AR_nil :argument_reads rho env w [] [] []
| AR_cons e es value values head tail :bound_reads rho env w e value head ->argument_reads rho env w es values tail ->
 argument_reads rho env w(e::es)(value::values)(head++tail).
Lemma bound_reads_erases rho env w e value reads :bound_reads rho env w e value reads ->
 bound_evaluates rho(map(denote rho)env)w e value.
Proof.
 intros[resolved[Run Trace]]; apply(@resolved_bound_evaluation e env resolved rho w value Run).
 eapply control_reads_erases; exact Trace.
Qed.
Lemma bound_evaluation_has_reads rho env w e value :bound_expr_scoped(length env)e ->
 bound_evaluates rho(map(denote rho)env)w e value ->exists reads,bound_reads rho env w e value reads.
Proof.
 intros Scope Eval; destruct(scoped_bound_expr_resolves e env Scope)as[resolved Run].
 apply(@resolved_bound_evaluation e env resolved rho w value Run)in Eval.
 destruct(control_evaluation_has_reads Eval)as[reads Trace]; exists reads,resolved; auto.
Qed.
Theorem argument_reads_erases rho env w es values reads :argument_reads rho env w es values reads ->
 arguments_evaluate rho(map(denote rho)env)w es values.
Proof. intro Trace; induction Trace; constructor; eauto using bound_reads_erases. Qed.
Theorem arguments_evaluation_has_reads rho env w es values :arguments_scoped(length env)es ->
 arguments_evaluate rho(map(denote rho)env)w es values ->exists reads,argument_reads rho env w es values reads.
Proof.
 intros Scope Eval; induction Eval.
 - exists []; constructor.
 - inversion Scope; subst; destruct(@bound_evaluation_has_reads rho env w x y H2 H)as[head Head].
   destruct(IHEval H3)as[tail Tail]; exists(head++tail); constructor; assumption.
Qed.
Lemma bound_reads_agree rho env w e value reads n rho' :below n(terms_vars env) ->below n(bound_expr_vars e) ->
 agrees_below n rho rho' ->bound_reads rho env w e value reads ->bound_reads rho' env w e value reads.
Proof.
 intros Env Vars Agree[resolved[Run Trace]]; exists resolved; split; [exact Run|].
 eapply control_reads_agree; [exact Trace|].
 apply (@bounded_agreement n _ rho rho'); [eapply resolve_bound_expr_bounded; eassumption|exact Agree].
Qed.
Theorem argument_reads_agree rho env w es values reads :argument_reads rho env w es values reads ->
 forall n rho',below n(terms_vars env) ->below n(arguments_vars es) ->agrees_below n rho rho' ->
 argument_reads rho' env w es values reads.
Proof.
 intro Trace; induction Trace; intros n rho' Env Vars Agree; [constructor|].
 apply below_app in Vars as[A B]; constructor.
 - eapply bound_reads_agree; eassumption.
 - apply IHTrace with(n:=n); assumption.
Qed.
Lemma bound_reads_owned rho env w e value reads :bound_reads rho env w e value reads ->Forall(wperm w)reads.
Proof. intros[resolved[Run Trace]]; eapply control_reads_owned; exact Trace. Qed.
Theorem argument_reads_owned rho env w es values reads :argument_reads rho env w es values reads ->Forall(wperm w)reads.
Proof. intro Trace; induction Trace; [constructor|apply Forall_app; split; [eapply bound_reads_owned; exact H|exact IHTrace]]. Qed.
Lemma bound_trace_footprint_owned rho env w e value reads old :subperm old(wperm w) ->
 bound_reads rho env w e value reads ->subperm(trace_footprint old reads)(wperm w).
Proof.
 intros Old Trace x[Before|Read]; [apply Old,Before|].
 pose proof(bound_reads_owned Trace)as Owned; apply Forall_forall with(x:=x)in Owned; assumption.
Qed.
