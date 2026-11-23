From Coq Require Import List.
From HybridQCP Require Import Memory SymbolicState EvalModes Expressions ConditionalEval
 BoundReadExpressions ExpressionReadFootprint ControlReadFootprint ArgumentReadFootprint.
Set Implicit Arguments.
Lemma expression_reads_deterministic rho w e v reads :expression_reads rho w e v reads ->
 forall v' reads',expression_reads rho w e v' reads' ->v=v' /\reads=reads'.
Proof.
 intro Trace; induction Trace; intros v' reads' Other; inversion Other; subst;
 repeat match goal with
 | IH:forall v' reads',expression_reads _ _ ?e v' reads' ->_, H:expression_reads _ _ ?e _ _ |- _ =>
   specialize(IH _ _ H); destruct IH as[Eqv Eqr]; subst
 end; split; congruence.
Qed.
Lemma control_reads_deterministic rho w e v reads :control_reads rho w e v reads ->
 forall v' reads',control_reads rho w e v' reads' ->v=v' /\reads=reads'.
Proof.
 intro Trace; induction Trace; intros v' reads' Other; inversion Other; subst;
 repeat match goal with
 | IH:forall v' reads',control_reads _ _ ?e v' reads' ->_, H:control_reads _ _ ?e _ _ |- _ =>
   specialize(IH _ _ H); destruct IH as[Eqv Eqr]; subst
 end; try contradiction; try(split; congruence).
 eapply expression_reads_deterministic; eassumption.
Qed.
Lemma bound_reads_deterministic rho env w e v reads :bound_reads rho env w e v reads ->
 forall v' reads',bound_reads rho env w e v' reads' ->v=v' /\reads=reads'.
Proof.
 intros[resolved[Run Trace]]v' reads'[resolved'[Run' Trace']].
 assert(resolved=resolved')by congruence; subst; eapply control_reads_deterministic; eassumption.
Qed.
Lemma argument_reads_deterministic rho env w es values reads :argument_reads rho env w es values reads ->
 forall values' reads',argument_reads rho env w es values' reads' ->values=values' /\reads=reads'.
Proof.
 intro Trace; induction Trace; intros values' reads' Other; inversion Other; subst; [auto|].
 match goal with H:bound_reads _ _ _ _ _ _, H':bound_reads _ _ _ _ _ _ |- _ =>
   destruct(@bound_reads_deterministic _ _ _ _ _ _ H _ _ H')as[Eqv Eqr]; subst end.
 match goal with H:argument_reads _ _ _ _ _ _ |- _ =>
   specialize(IHTrace _ _ H); destruct IHTrace as[Eqv Eqr]; subst end; auto.
Qed.
