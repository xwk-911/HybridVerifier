From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes Expressions ConditionalEval
 QuantifiedAssertions BoundReadExpressions ReadArguments ExpressionReadFootprint ControlReadFootprint
 ArgumentReadFootprint BoundValueReadTrace.
Import ListNotations.
Set Implicit Arguments.
Theorem resolved_bound_value_reads e :forall env resolved rho w value reads,
 resolve_bound_expr env e=Some resolved ->
 (bound_value_reads rho(map(denote rho)env)w e value reads <->control_reads rho w resolved value reads).
Proof.
 induction e as[t|x T|a IH T|op a IH|op a IHa b IHb|g IHg a IHa b IHb];
 intros env resolved rho w value reads Run; cbn in Run.
 - destruct(resolve_term env t)as[u|]eqn:R; inversion Run; subst resolved.
   pose proof(@resolve_term_sound t env rho u R)as Value; split; intro Trace.
   + inversion Trace; subst; assert(value=denote rho u)by congruence; subst value; constructor; constructor.
   + inversion Trace; subst; match goal with H:expression_reads _ _ _ _ _ |- _=>inversion H; subst end.
     constructor; exact Value.
 - inversion Run; subst resolved; split; intro Trace.
   + inversion Trace; subst; constructor; eapply XR_local; eassumption.
   + inversion Trace; subst; match goal with H:expression_reads _ _ _ _ _ |- _=>inversion H; subst end.
     eapply BVR_local; eassumption.
 - destruct(resolve_bound_expr env a)as[aa|]eqn:A; inversion Run; subst resolved.
   split; intro Trace; inversion Trace; subst.
   + eapply CR_read; [apply(IH env aa rho w _ _ A); eassumption|eassumption|eassumption|eassumption].
   + eapply BVR_read; [apply(IH env aa rho w _ _ A); eassumption|eassumption|eassumption|eassumption].
 - destruct(resolve_bound_expr env a)as[aa|]eqn:A; inversion Run; subst resolved.
   split; intro Trace; inversion Trace; subst; constructor; apply(IH env aa rho w _ _ A); assumption.
 - destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate].
   destruct(resolve_bound_expr env b)as[bb|]eqn:B; inversion Run; subst resolved.
   split; intro Trace; inversion Trace; subst; constructor;
     [apply(IHa env aa rho w _ _ A)|apply(IHb env bb rho w _ _ B)|apply(IHa env aa rho w _ _ A)|apply(IHb env bb rho w _ _ B)]; assumption.
 - destruct(resolve_bound_expr env g)as[gg|]eqn:G; [|discriminate].
   destruct(resolve_bound_expr env a)as[aa|]eqn:A; [|discriminate].
   destruct(resolve_bound_expr env b)as[bb|]eqn:B; inversion Run; subst resolved.
   split; intro Trace; inversion Trace; subst.
   + eapply CR_true; [apply(IHg env gg rho w _ _ G); eassumption|eassumption|apply(IHa env aa rho w _ _ A); eassumption].
   + apply CR_false; [apply(IHg env gg rho w _ _ G)|apply(IHb env bb rho w _ _ B)]; assumption.
   + eapply BVR_true; [apply(IHg env gg rho w _ _ G); eassumption|eassumption|apply(IHa env aa rho w _ _ A); eassumption].
   + apply BVR_false; [apply(IHg env gg rho w _ _ G)|apply(IHb env bb rho w _ _ B)]; assumption.
Qed.
Theorem bound_reads_value_environment rho env w e value reads :bound_expr_scoped(length env)e ->
 (bound_reads rho env w e value reads <->bound_value_reads rho(map(denote rho)env)w e value reads).
Proof.
 intro Scope; destruct(scoped_bound_expr_resolves e env Scope)as[resolved Run]; split.
 - intros[out[Other Trace]]; rewrite Run in Other; inversion Other; subst out.
   apply(@resolved_bound_value_reads e env resolved rho w value reads Run),Trace.
 - intro Trace; exists resolved; split; [exact Run|].
   apply(@resolved_bound_value_reads e env resolved rho w value reads Run),Trace.
Qed.
Theorem argument_reads_value_environment es :forall rho env w values reads,arguments_scoped(length env)es ->
 (argument_reads rho env w es values reads <->argument_value_reads rho(map(denote rho)env)w es values reads).
Proof.
 induction es as[|e es IH]; intros rho env w values reads Scope.
 - split; intro Trace; inversion Trace; constructor.
 - inversion Scope as[|ee rest Se Ses]; subst.
   split; intro Trace; inversion Trace; subst; constructor.
   + apply bound_reads_value_environment; assumption.
   + apply IH; assumption.
   + apply bound_reads_value_environment; assumption.
   + apply IH; assumption.
Qed.
