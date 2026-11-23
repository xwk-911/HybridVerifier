From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders ResourceProduction Expand
  ElaborationClosure ElaborationInterface ControlExpansion ControlElaboration BoundReadExpressions AliasControl.
Import ListNotations.
Set Implicit Arguments.

(* Resolve lexical witnesses, then reuse the actual QCP expansion algorithm.
   Alternatives retain their own fresh supply, resource delta and path tests. *)
Definition expand_bound_control check s env e origin := match resolve_bound_expr env e with
  | Some resolved=>expand_alias_control check s resolved origin | None=>[] end.
Theorem expand_bound_control_scoped check s env e origin :
  bounded_state origin s ->below origin(terms_vars env) ->below origin(bound_expr_vars e) ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))(expand_bound_control check s env e origin).
Proof.
  intros State Env Expr; unfold expand_bound_control; destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|constructor].
  apply alias_control_expansion_scoped; [exact State|]. exact(@resolve_bound_expr_bounded e env resolved origin Env Expr Res).
Qed.
Theorem expand_bound_control_correct pred nl rho check s w env e origin p :
  symcheck_sound check ->In p(expand_bound_control check s env e origin) ->path_holds rho p ->
  models pred nl rho(expanded_state s(path_out p))w ->
  bound_evaluates rho(map(denote rho)env)w e(denote rho(expanded_value(path_out p))).
Proof.
  intros Sound Member Tests Model; unfold expand_bound_control in Member.
  destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|contradiction].
  apply(@resolved_bound_evaluation e env resolved rho w _ Res).
  eapply expand_alias_control_correct; eassumption.
Qed.
Theorem closed_bound_test_evaluates pred nl rho check context w env e origin po pc :
  symcheck_sound check ->models pred nl rho context w ->bounded_state origin context ->
  below origin(terms_vars env) ->below origin(bound_expr_vars e) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  formula_meaning pred rho[](closed_control origin(expand_bound_control check context env e origin))(wmem w)pc ->
  subperm pc(wperm w) ->disjoint pc po ->
  exists value,bound_evaluates rho(map(denote rho)env)w e value /\value<>0.
Proof.
  intros Sound Model State Env Expr Heap Subo Formula Subc Separate.
  unfold expand_bound_control in Formula; destruct(resolve_bound_expr env e)as[resolved|]eqn:Res.
  - assert(below origin(cexpr_vars resolved))as Bound by exact(@resolve_bound_expr_bounded e env resolved origin Env Expr Res).
    apply(@closed_control_meaning pred rho origin(expand_alias_control check context resolved origin)(wmem w)pc
      (@alias_control_expansion_scoped check context resolved origin State Bound))in Formula.
    destruct(@alias_control_meaning_evaluates pred nl rho check context w resolved origin po pc Sound Model State Bound
      Heap Subo Formula Subc Separate)as[value[Eval Nonzero]].
    exists value; split; [apply(@resolved_bound_evaluation e env resolved rho w value Res); exact Eval|exact Nonzero].
  - destruct Formula as[Impossible _]; contradiction.
Qed.

Definition eval_bound mode check s env e n log K := match resolve_bound_expr env e with
  | Some resolved=>ceval mode check s resolved n log K | None=>(false,log) end.
Lemma eval_bound_keeps_log mode check s env e n log K : kont_keeps_log K ->forall v,In v log ->
  In v(snd(eval_bound mode check s env e n log K)).
Proof.
  intros Keep v Member; unfold eval_bound; destruct(resolve_bound_expr env e)as[resolved|];
    [apply ceval_keeps_log; assumption|exact Member].
Qed.
Theorem eval_bound_sound pred nl rho mode check s w env e n log K final :
  symcheck_sound check ->models pred nl rho s w ->bounded_state n s ->
  below n(terms_vars env) ->below n(bound_expr_vars e) ->
  (mode=Producing ->exists v,bound_evaluates rho(map(denote rho)env)w e v) ->kont_keeps_log K ->
  eval_bound mode check s env e n log K=(true,final) ->log_valid pred nl final ->
  exists rho' out after_log,
    agrees_below n rho rho' /\n<=next_symbol out /\bounded_state(next_symbol out)(output_state out) /\
    below(next_symbol out)(term_vars(output_value out)) /\models pred nl rho'(output_state out)w /\
    bound_evaluates rho(map(denote rho)env)w e(denote rho'(output_value out)) /\
    K out=(true,after_log) /\log_valid pred nl after_log.
Proof.
  intros Sound Model State Env Expr Frame Keep Run Valid; unfold eval_bound in Run.
  destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|discriminate].
  assert(below n(cexpr_vars resolved))as Bound by exact(@resolve_bound_expr_bounded e env resolved n Env Expr Res).
  assert(mode=Producing ->exists v,cevaluates rho w resolved v)as ProducingFrame.
  { intro Mode; destruct(Frame Mode)as[v Eval]; exists v; apply(@resolved_bound_evaluation e env resolved rho w v Res); exact Eval. }
  destruct(@ceval_sound resolved pred nl rho mode check s w n log K final Sound Model State Bound ProducingFrame Keep Run Valid)
    as[rho'[out[after_log[Agree[Le[BoundState[BoundValue[OutModel[Eval[Next Checked]]]]]]]]]].
  exists rho',out,after_log; split; [exact Agree|]. split; [exact Le|]. split; [exact BoundState|].
  split; [exact BoundValue|]. split; [exact OutModel|]. split; [|split; assumption].
  apply(@resolved_bound_evaluation e env resolved rho w _ Res); exact Eval.
Qed.
