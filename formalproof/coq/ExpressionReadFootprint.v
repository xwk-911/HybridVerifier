From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions QuantifiedSupport ExactLoadFootprint.
Import ListNotations.
Set Implicit Arguments.

(* Concrete addresses in evaluation order; repeated reads remain visible. *)
Inductive expression_reads (rho:valuation) (w:world) :expr->nat->list nat->Prop :=
| XR_value t : expression_reads rho w (EValue t) (denote rho t) []
| XR_local x T a value : wenv w x=Some a ->wperm w a ->a<>0 ->
  wmem w a=Some(T,Some value) ->expression_reads rho w (ELocal x T) value [a]
| XR_read e T a value reads : expression_reads rho w e a reads ->wperm w a ->a<>0 ->
  wmem w a=Some(T,Some value) ->expression_reads rho w (ERead e T) value (reads++[a])
| XR_unary op e value reads : expression_reads rho w e value reads ->
  expression_reads rho w (EUnary op e) (op value) reads
| XR_binary op a b va vb ra rb : expression_reads rho w a va ra ->expression_reads rho w b vb rb ->
  expression_reads rho w (EBinary op a b) (op va vb) (ra++rb).
Theorem expression_reads_erases rho w e value reads :
 expression_reads rho w e value reads -> evaluates rho w e value.
Proof. intro Trace; induction Trace; econstructor; eassumption. Qed.
Theorem evaluation_has_reads rho w e value :
 evaluates rho w e value ->exists reads,expression_reads rho w e value reads.
Proof.
 intro Eval; induction Eval.
 - exists []; constructor.
 - eexists; econstructor; eassumption.
 - destruct IHEval as[reads Trace]; eexists; econstructor; eassumption.
 - destruct IHEval as[reads Trace]; eexists; econstructor; eassumption.
 - destruct IHEval1 as[ra A]; destruct IHEval2 as[rb B]; eexists; econstructor; eassumption.
Qed.
Theorem expression_reads_owned rho w e value reads :
 expression_reads rho w e value reads ->Forall (wperm w) reads.
Proof.
 intro Trace; induction Trace.
 - constructor.
 - constructor; [exact H0|constructor].
 - apply Forall_app; split; [exact IHTrace|constructor; [exact H|constructor]].
 - exact IHTrace.
 - apply Forall_app; auto.
Qed.
Theorem expression_reads_agree rho w e value reads :
 expression_reads rho w e value reads ->forall rho',agree_on(expr_vars e)rho rho' ->expression_reads rho' w e value reads.
Proof.
 intro Trace; induction Trace; intros rho' Agree.
 - rewrite (@term_agree rho rho' t Agree); constructor.
 - econstructor; eassumption.
 - econstructor; [apply IHTrace,Agree|eassumption|eassumption|eassumption].
 - constructor; apply IHTrace,Agree.
 - apply agree_app in Agree as[A B]; constructor; [apply IHTrace1,A|apply IHTrace2,B].
Qed.
Definition trace_footprint (old:permission) reads :permission :=fun x=>old x \/ In x reads.
Lemma trace_footprint_nil old x :trace_footprint old [] x <-> old x.
Proof. unfold trace_footprint; cbn; tauto. Qed.
Lemma trace_footprint_singleton old address x :
 trace_footprint old [address] x <->load_footprint old address x.
Proof. unfold trace_footprint,load_footprint; cbn; intuition congruence. Qed.
Lemma trace_footprint_append old ra rb x :
 trace_footprint (trace_footprint old ra) rb x <->trace_footprint old(ra++rb)x.
Proof. unfold trace_footprint; rewrite in_app_iff; tauto. Qed.
Lemma trace_footprint_read old reads address x :
 load_footprint (trace_footprint old reads) address x <->trace_footprint old(reads++[address])x.
Proof. unfold trace_footprint,load_footprint; rewrite in_app_iff; cbn; intuition congruence. Qed.
Theorem trace_footprint_owned rho w e value reads old :
 subperm old(wperm w) ->expression_reads rho w e value reads ->subperm(trace_footprint old reads)(wperm w).
Proof.
 intros Old Trace x [Before|Read]; [apply Old,Before|].
 pose proof(expression_reads_owned Trace)as Owned; apply Forall_forall with(x:=x)in Owned; assumption.
Qed.
