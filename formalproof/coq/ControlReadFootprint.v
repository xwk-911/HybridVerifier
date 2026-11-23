From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedSupport ExpressionReadFootprint.
Import ListNotations.
Set Implicit Arguments.
Inductive control_reads (rho:valuation) (w:world) :cexpr->nat->list nat->Prop :=
| CR_atom e v reads :expression_reads rho w e v reads ->control_reads rho w(CAtom e)v reads
| CR_true g a b v result rg ra :control_reads rho w g v rg ->v<>0 ->control_reads rho w a result ra ->
 control_reads rho w(CIf g a b)result(rg++ra)
| CR_false g a b result rg rb :control_reads rho w g 0 rg ->control_reads rho w b result rb ->
 control_reads rho w(CIf g a b)result(rg++rb)
| CR_unary op e v reads :control_reads rho w e v reads ->control_reads rho w(CUnary op e)(op v)reads
| CR_binary op a b va vb ra rb :control_reads rho w a va ra ->control_reads rho w b vb rb ->
 control_reads rho w(CBinary op a b)(op va vb)(ra++rb)
| CR_read e T a value reads :control_reads rho w e a reads ->wperm w a ->a<>0 ->wmem w a=Some(T,Some value) ->
 control_reads rho w(CRead e T)value(reads++[a]).
Theorem control_reads_erases rho w e value reads :control_reads rho w e value reads ->cevaluates rho w e value.
Proof. intro Trace; induction Trace.
 - constructor; eapply expression_reads_erases; eassumption.
 - eapply CE_if_true; eassumption.
 - apply CE_if_false; assumption.
 - constructor; assumption.
 - constructor; assumption.
 - econstructor; eassumption.
Qed.
Theorem control_evaluation_has_reads rho w e value :cevaluates rho w e value ->exists reads,control_reads rho w e value reads.
Proof.
 intro Eval; induction Eval.
 - destruct(evaluation_has_reads H)as[reads Trace]; eexists; constructor; exact Trace.
 - destruct IHEval1 as[rg G]; destruct IHEval2 as[ra A]; eexists; econstructor; eassumption.
 - destruct IHEval1 as[rg G]; destruct IHEval2 as[rb B]; eexists; apply CR_false; eassumption.
 - destruct IHEval as[reads Trace]; eexists; constructor; exact Trace.
 - destruct IHEval1 as[ra A]; destruct IHEval2 as[rb B]; eexists; constructor; eassumption.
 - destruct IHEval as[reads Trace]; eexists; econstructor; eassumption.
Qed.
Theorem control_reads_owned rho w e value reads :control_reads rho w e value reads ->Forall(wperm w)reads.
Proof.
 intro Trace; induction Trace.
 - eapply expression_reads_owned; eassumption.
 - apply Forall_app; auto.
 - apply Forall_app; auto.
 - exact IHTrace.
 - apply Forall_app; auto.
 - apply Forall_app; split; [exact IHTrace|constructor; [exact H|constructor]].
Qed.
Theorem control_reads_agree rho w e value reads :control_reads rho w e value reads ->
 forall rho',agree_on(cexpr_vars e)rho rho' ->control_reads rho' w e value reads.
Proof.
 intro Trace; induction Trace; intros rho' Agree.
 - constructor; eapply expression_reads_agree; eassumption.
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   eapply CR_true; [apply IHTrace1,G|exact H|apply IHTrace2,A].
 - apply agree_app in Agree as[G Rest]; apply agree_app in Rest as[A B].
   apply CR_false; [apply IHTrace1,G|apply IHTrace2,B].
 - constructor; apply IHTrace,Agree.
 - apply agree_app in Agree as[A B]; constructor; [apply IHTrace1,A|apply IHTrace2,B].
 - econstructor; [apply IHTrace,Agree|exact H|exact H0|exact H1].
Qed.
Theorem control_trace_footprint_owned rho w e value reads old :
 subperm old(wperm w) ->control_reads rho w e value reads ->subperm(trace_footprint old reads)(wperm w).
Proof.
 intros Old Trace x[Before|Read]; [apply Old,Before|].
 pose proof(control_reads_owned Trace)as Owned; apply Forall_forall with(x:=x)in Owned; assumption.
Qed.
