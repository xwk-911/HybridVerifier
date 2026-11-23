From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ResourceProduction ProductionBinders QuantifiedSupport Expand ControlExpansion AliasLoad AliasControl
  InitializedLoadCoverage AliasExprCoverage AliasControlCoverage BoundReadExpressions BoundReadExpansion ReadArguments.
Import ListNotations.
Set Implicit Arguments.
Definition bound_locals_covered gs env e := forall resolved,resolve_bound_expr env e=Some resolved ->control_locals_covered gs resolved.
Definition argument_locals_covered gs env es := Forall(bound_locals_covered gs env)es.
Theorem bound_control_coverage pred nl rho check s w env e n value :
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(bound_expr_vars e) ->
  bound_expr_scoped(length env)e ->initialized_heap(h(freeze s)) ->bound_locals_covered(gamma(freeze s))env e ->
  bound_evaluates rho(map(denote rho)env)w e value ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_bound_control check s env e n) /\path_holds rho' p /\
    models pred nl rho'(expanded_state s(path_out p))w /\denote rho'(expanded_value(path_out p))=value.
Proof.
  intros Sound Model State Env Vars Scope Shape Locals Eval.
  destruct(scoped_bound_expr_resolves e env Scope)as[resolved Res].
  assert(cevaluates rho w resolved value)as E by(apply(@resolved_bound_evaluation e env resolved rho w value Res); exact Eval).
  destruct(@alias_control_coverage resolved pred nl rho check s w n value Sound Model State
    (@resolve_bound_expr_bounded e env resolved n Env Vars Res)Shape(Locals resolved Res)E)as[rho'[p[A[Member Rest]]]].
  exists rho',p; split; [exact A|]. split; [unfold expand_bound_control; rewrite Res; exact Member|exact Rest].
Qed.
Lemma bound_delta_initialized check s env e n p :
  In p(expand_bound_control check s env e n) ->initialized_heap(expanded_delta(path_out p)).
Proof.
  unfold expand_bound_control; destruct(resolve_bound_expr env e); intro Member; [eapply alias_control_delta_initialized; eassumption|contradiction].
Qed.
Theorem arguments_coverage es : forall pred nl rho check s w env n values,
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->initialized_heap(h(freeze s)) ->argument_locals_covered(gamma(freeze s))env es ->
  arguments_evaluate rho(map(denote rho)env)w es values ->
  exists rho' p,agrees_below n rho rho' /\In p(expand_arguments check s env es n) /\argument_holds rho' p /\
    models pred nl rho'(argument_state s p)w /\terms_denote rho'(argument_values p)=values.
Proof.
  induction es as[|e es IH]; intros pred nl rho check s w env n values Sound Model State Env Vars Scope Shape Locals Eval.
  - inversion Eval; subst; exists rho,(ArgumentPath[]n[][]); split; [intros x Lt; reflexivity|].
    split; [left; reflexivity|]. split; [constructor|]. split; [unfold argument_state; cbn; rewrite add_resources_nil; exact Model|reflexivity].
  - inversion Eval; subst; inversion Scope as[|a rest Se Ses]; subst; inversion Locals as[|a rest Le Les]; subst.
    change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Ve Ves].
    match goal with E:bound_evaluates rho(map(denote rho)env)w e ?v |- _=>
      destruct(@bound_control_coverage pred nl rho check s w env e n v Sound Model State Env Ve Se Shape Le E)
        as[rho1[head[A1[Head[Th[Model1 Value1]]]]]] end.
    destruct(@expand_bound_path_bounded check s env e n head State Env Ve Head)as[Leh[Sh[Vh Bh]]].
    assert(initialized_heap(h(freeze(expanded_state s(path_out head)))))as Shape1.
    { apply initialized_expanded; [exact Shape|eapply bound_delta_initialized; exact Head]. }
    match goal with E:Forall2(bound_evaluates rho(map(denote rho)env)w)es ?vs |- _=>
      assert(arguments_evaluate rho1(map(denote rho1)env)w es vs)as Eval1 by
        (apply(@arguments_evaluate_below_agree es env n rho rho1 w vs Ses Env Ves A1); exact E);
      destruct(IH pred nl rho1 check(expanded_state s(path_out head))w env(expanded_next(path_out head))vs Sound Model1 Sh
        (@below_mono n _ _ Leh Env)(@below_mono n _ _ Leh Ves)Ses Shape1 Les Eval1)
        as[rho2[tail[A2[Tail[Tt[Model2 Value2]]]]]] end.
    exists rho2,(prepend_argument head tail); split; [eapply agrees_compose; eassumption|].
    split; [cbn; apply in_flat_map; exists head; split; [exact Head|apply in_map; exact Tail]|].
    split; [apply argument_holds_prepend; split; [eapply path_holds_shift; eassumption|exact Tt]|].
    split; [rewrite argument_state_prepend; exact Model2|].
    change(denote rho2(expanded_value(path_out head))::terms_denote rho2(argument_values tail)=y::l').
    rewrite(@term_below_agree _ rho1 rho2 _ Vh A2),Value1,Value2; reflexivity.
Qed.
