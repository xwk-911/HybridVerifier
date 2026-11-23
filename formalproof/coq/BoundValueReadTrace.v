From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedAssertions QuantifiedSupport BoundReadExpressions ReadArguments.
Import ListNotations.
Set Implicit Arguments.
(* Source-facing logical environments contain values, not compiler symbols. *)
Inductive bound_value_reads (rho:valuation) (env:list nat) (w:world) :bound_expr->nat->list nat->Prop :=
| BVR_value t v :eval_qterm rho env t=Some v ->bound_value_reads rho env w(BValue t)v[]
| BVR_local x T a v :wenv w x=Some a ->wperm w a ->a<>0 ->wmem w a=Some(T,Some v) ->
 bound_value_reads rho env w(BLocal x T)v[a]
| BVR_read e T a v reads :bound_value_reads rho env w e a reads ->wperm w a ->a<>0 ->wmem w a=Some(T,Some v) ->
 bound_value_reads rho env w(BRead e T)v(reads++[a])
| BVR_unary op e v reads :bound_value_reads rho env w e v reads ->bound_value_reads rho env w(BUnary op e)(op v)reads
| BVR_binary op a b va vb ra rb :bound_value_reads rho env w a va ra ->bound_value_reads rho env w b vb rb ->
 bound_value_reads rho env w(BBinary op a b)(op va vb)(ra++rb)
| BVR_true g a b v result rg ra :bound_value_reads rho env w g v rg ->v<>0 ->bound_value_reads rho env w a result ra ->
 bound_value_reads rho env w(BIf g a b)result(rg++ra)
| BVR_false g a b result rg rb :bound_value_reads rho env w g 0 rg ->bound_value_reads rho env w b result rb ->
 bound_value_reads rho env w(BIf g a b)result(rg++rb).
Theorem bound_value_reads_erases rho env w e value reads :bound_value_reads rho env w e value reads ->bound_evaluates rho env w e value.
Proof.
 intro Trace; induction Trace.
 - constructor; assumption.
 - apply BE_local; econstructor; eassumption.
 - eapply BE_read; eassumption.
 - constructor; assumption.
 - constructor; assumption.
 - eapply BE_true; eassumption.
 - apply BE_false; assumption.
Qed.
Theorem bound_evaluation_value_reads rho env w e value :bound_evaluates rho env w e value ->
 exists reads,bound_value_reads rho env w e value reads.
Proof.
 intro Eval; induction Eval.
 - exists []; constructor; exact H.
 - inversion H; subst; eexists; econstructor; eassumption.
 - destruct IHEval as[reads Trace]; eexists; eapply BVR_read; eassumption.
 - destruct IHEval as[reads Trace]; eexists; constructor; exact Trace.
 - destruct IHEval1 as[ra A]; destruct IHEval2 as[rb B]; eexists; constructor; eassumption.
 - destruct IHEval1 as[rg G]; destruct IHEval2 as[ra A]; eexists; eapply BVR_true; eassumption.
 - destruct IHEval1 as[rg G]; destruct IHEval2 as[rb B]; eexists; apply BVR_false; eassumption.
Qed.
Theorem bound_value_reads_owned rho env w e value reads :bound_value_reads rho env w e value reads ->Forall(wperm w)reads.
Proof.
 intro Trace; induction Trace.
 - constructor.
 - constructor; [exact H0|constructor].
 - apply Forall_app; split; [exact IHTrace|constructor; [exact H|constructor]].
 - exact IHTrace.
 - apply Forall_app; auto.
 - apply Forall_app; auto.
 - apply Forall_app; auto.
Qed.
Theorem bound_value_reads_agree rho env w e value reads :bound_value_reads rho env w e value reads ->
 forall rho',agree_on(bound_expr_vars e)rho rho' ->bound_value_reads rho' env w e value reads.
Proof.
 intro Trace; induction Trace; intros rho' Agree.
 - constructor; rewrite <-(@eval_qterm_agree t rho rho' env Agree); exact H.
 - econstructor; eassumption.
 - eapply BVR_read; [apply IHTrace,Agree|exact H|exact H0|exact H1].
 - constructor; apply IHTrace,Agree.
 - apply agree_app in Agree as[A B]; constructor; [apply IHTrace1,A|apply IHTrace2,B].
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   eapply BVR_true; [apply IHTrace1,G|exact H|apply IHTrace2,A].
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   apply BVR_false; [apply IHTrace1,G|apply IHTrace2,B].
Qed.
Inductive argument_value_reads rho env w :list bound_expr->list nat->list nat->Prop :=
| AVR_nil :argument_value_reads rho env w [] [] []
| AVR_cons e es v vs head tail :bound_value_reads rho env w e v head ->argument_value_reads rho env w es vs tail ->
 argument_value_reads rho env w(e::es)(v::vs)(head++tail).
Theorem argument_value_reads_erases rho env w es values reads :argument_value_reads rho env w es values reads ->
 arguments_evaluate rho env w es values.
Proof. intro Trace; induction Trace; constructor; eauto using bound_value_reads_erases. Qed.
Theorem arguments_evaluation_value_reads rho env w es values :arguments_evaluate rho env w es values ->
 exists reads,argument_value_reads rho env w es values reads.
Proof.
 intro Eval; induction Eval; [exists []; constructor|].
 destruct(bound_evaluation_value_reads H)as[head Head]; destruct IHEval as[tail Tail]; eexists; constructor; eassumption.
Qed.
