From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  ResourceProduction QuantifiedSupport Expand ControlExpansion AliasControl BoundReadExpressions BoundReadExpansion.
Import ListNotations.
Set Implicit Arguments.

(* Arguments are expanded left to right against one path-local resource state.
   The tail sees the head's cached reads, but other alternatives do not. *)
Record argument_path := ArgumentPath {
  argument_values:list term; argument_next:nat;
  argument_delta:list resource; argument_tests:list term }.
Definition argument_state s p := add_resources s(argument_delta p).
Definition argument_holds rho p := Forall(fun t=>denote rho t<>0)(argument_tests p).
Definition prepend_argument head tail := ArgumentPath
  (expanded_value(path_out head)::argument_values tail)(argument_next tail)
  (argument_delta tail++expanded_delta(path_out head))(path_tests head++argument_tests tail).
Fixpoint expand_arguments check context env es n := match es with
  | []=>[ArgumentPath[]n[][]]
  | e::es=>flat_map(fun head=>map(prepend_argument head)
      (expand_arguments check(expanded_state context(path_out head))env es(expanded_next(path_out head))))
      (expand_bound_control check context env e n) end.
Definition arguments_vars es := flat_map bound_expr_vars es.
Definition arguments_scoped depth es := Forall(bound_expr_scoped depth)es.
Definition arguments_evaluate rho env w es vs := Forall2(bound_evaluates rho env w)es vs.
Definition arguments_bounded n p := below n(terms_vars(argument_values p)) /\below n(terms_vars(argument_tests p)).

Lemma argument_state_prepend s head tail :
  argument_state s(prepend_argument head tail)=argument_state(expanded_state s(path_out head))tail.
Proof. unfold argument_state,expanded_state,prepend_argument; cbn; rewrite add_resources_compose; reflexivity. Qed.
Lemma argument_holds_prepend rho head tail :
  argument_holds rho(prepend_argument head tail) <->path_holds rho head /\argument_holds rho tail.
Proof. unfold argument_holds,path_holds; cbn; apply Forall_app. Qed.
Theorem expand_arguments_correct es : forall pred nl rho check context w env n p,
  symcheck_sound check ->In p(expand_arguments check context env es n) ->argument_holds rho p ->
  models pred nl rho(argument_state context p)w ->
  arguments_evaluate rho(map(denote rho)env)w es(terms_denote rho(argument_values p)).
Proof.
  induction es as[|e es IH]; intros pred nl rho check context w env n p Sound Member Tests Model; cbn in Member.
  - destruct Member as[<-|[]]; constructor.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    apply argument_holds_prepend in Tests as[HeadTests TailTests]; rewrite argument_state_prepend in Model.
    constructor.
    + eapply expand_bound_control_correct; [exact Sound|exact Head|exact HeadTests|].
      eapply models_added_inv; exact Model.
    + exact(IH pred nl rho check(expanded_state context(path_out head))w env(expanded_next(path_out head))tail Sound Tail TailTests Model).
Qed.
Lemma expand_bound_path_bounded check context env e n p :
  bounded_state n context ->below n(terms_vars env) ->below n(bound_expr_vars e) ->
  In p(expand_bound_control check context env e n) ->
  n<=expanded_next(path_out p) /\bounded_state(expanded_next(path_out p))(expanded_state context(path_out p)) /\
  path_bounded(expanded_next(path_out p))p.
Proof.
  intros State Env Expr Member; unfold expand_bound_control in Member.
  destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|contradiction].
  eapply expand_alias_control_bounded; [exact State|exact(@resolve_bound_expr_bounded e env resolved n Env Expr Res)|exact Member].
Qed.
Theorem expand_arguments_bounded es : forall check context env n p,
  bounded_state n context ->below n(terms_vars env) ->below n(arguments_vars es) ->
  In p(expand_arguments check context env es n) ->
  n<=argument_next p /\bounded_state(argument_next p)(argument_state context p) /\arguments_bounded(argument_next p)p.
Proof.
  induction es as[|e es IH]; intros check context env n p State Env Vars Member; cbn in Member.
  - destruct Member as[<-|[]]; split; [cbn; lia|]. split.
    + unfold argument_state; cbn; rewrite add_resources_nil; exact State.
    + split; intros x H; contradiction.
  - change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Expr Rest].
    apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    destruct(@expand_bound_path_bounded check context env e n head State Env Expr Head)as[Leh[Sh[Vh Th]]].
    destruct(IH check(expanded_state context(path_out head))env(expanded_next(path_out head))tail Sh
      (@below_mono n _ _ Leh Env)(@below_mono n _ _ Leh Rest)Tail)as[Let[St[Vt Tt]]].
    split; [cbn; lia|]. split; [rewrite argument_state_prepend; exact St|].
    split.
    + change(below(argument_next tail)(term_vars(expanded_value(path_out head))++terms_vars(argument_values tail))).
      apply below_app; split; [eapply below_mono; eauto|exact Vt].
    + unfold terms_vars; cbn; rewrite flat_map_app; apply below_app; split; [eapply below_mono; eauto|exact Tt].
Qed.
Theorem arguments_evaluate_below_agree es : forall env n rho rho' w vs,
  arguments_scoped(length env)es ->below n(terms_vars env) ->below n(arguments_vars es) ->agrees_below n rho rho' ->
  (arguments_evaluate rho(map(denote rho)env)w es vs <->arguments_evaluate rho'(map(denote rho')env)w es vs).
Proof.
  induction es as[|e es IH]; intros env n rho rho' w vs Scope Env Vars Agree; destruct vs as[|v vs];
    try solve[split; intro H; inversion H; constructor].
  inversion Scope as[|a rest Se Ses]; subst.
  change(below n(bound_expr_vars e++arguments_vars es))in Vars; apply below_app in Vars as[Be Bes].
  split; intro Eval; inversion Eval; subst; constructor.
  - apply(@bound_evaluates_below_agree e env n rho rho' w v Se Env Be Agree); assumption.
  - apply(IH env n rho rho' w vs Ses Env Bes Agree); assumption.
  - apply(@bound_evaluates_below_agree e env n rho rho' w v Se Env Be Agree); assumption.
  - apply(IH env n rho rho' w vs Ses Env Bes Agree); assumption.
Qed.
Theorem expand_arguments_arity es : forall check context env n p,
  In p(expand_arguments check context env es n) ->length(argument_values p)=length es.
Proof.
  induction es as[|e es IH]; intros check context env n p Member; cbn in Member.
  - destruct Member as[<-|[]]; reflexivity.
  - apply in_flat_map in Member as[head[Head Tail]]; apply in_map_iff in Tail as[tail[<- Tail]].
    cbn; f_equal; eapply IH; exact Tail.
Qed.
