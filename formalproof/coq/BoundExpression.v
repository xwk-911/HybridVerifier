From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ResourceProduction Expand ElaborationClosure ElaborationInterface
  ControlExpansion ControlElaboration Rebinding BoundControl.
Import ListNotations.
Set Implicit Arguments.

Fixpoint rebind_expr args e := match e with
  | EValue t=>EValue(rebind_term args t) | ELocal x T=>ELocal x T
  | ERead e T=>ERead(rebind_expr args e)T
  | EUnary op e=>EUnary op(rebind_expr args e)
  | EBinary op a b=>EBinary op(rebind_expr args a)(rebind_expr args b) end.
Theorem rebind_expr_evaluates e : forall rho args w v,
  evaluates rho w(rebind_expr args e)v <-> evaluates(parameter_valuation rho args)w e v.
Proof.
  induction e as [t|x T|e IH T|op e IH|op a IHa b IHb]; intros rho args w v; cbn.
  - split; intro E; inversion E; subst.
    + rewrite rebind_term_meaning; constructor.
    + rewrite <-rebind_term_meaning; constructor.
  - split; intro E; inversion E; subst; econstructor; eauto.
  - split; intro E; inversion E; subst; econstructor; try eassumption; apply IH; assumption.
  - split; intro E; inversion E; subst; constructor; apply IH; assumption.
  - split; intro E; inversion E; subst; constructor; [apply IHa|apply IHb|apply IHa|apply IHb]; assumption.
Qed.
Fixpoint rebind_cexpr args e := match e with
  | CAtom e=>CAtom(rebind_expr args e)
  | CIf g y f=>CIf(rebind_cexpr args g)(rebind_cexpr args y)(rebind_cexpr args f)
  | CUnary op e=>CUnary op(rebind_cexpr args e)
  | CBinary op a b=>CBinary op(rebind_cexpr args a)(rebind_cexpr args b)
  | CRead e T=>CRead(rebind_cexpr args e)T end.
Theorem rebind_cexpr_evaluates e : forall rho args w v,
  cevaluates rho w(rebind_cexpr args e)v <-> cevaluates(parameter_valuation rho args)w e v.
Proof.
  induction e as [e|g IHg y IHy f IHf|op e IH|op a IHa b IHb|e IH T]; intros rho args w v; cbn.
  - split; intro E; inversion E; subst; constructor; apply rebind_expr_evaluates; assumption.
  - split; intro E; inversion E; subst.
    + eapply CE_if_true; [apply IHg; eassumption|eassumption|apply IHy; eassumption].
    + eapply CE_if_false; [apply IHg; eassumption|apply IHf; eassumption].
    + eapply CE_if_true; [apply IHg; eassumption|eassumption|apply IHy; eassumption].
    + eapply CE_if_false; [apply IHg; eassumption|apply IHf; eassumption].
  - split; intro E; inversion E; subst; constructor; apply IH; assumption.
  - split; intro E; inversion E; subst; constructor; [apply IHa|apply IHb|apply IHa|apply IHb]; assumption.
  - split; intro E; inversion E; subst; econstructor; try eassumption; apply IH; assumption.
Qed.

(* A canonical context for parameter expressions: no cached program heap or
   local-variable values influence the required resource footprint. Parameter
   acquisition is a separate source evaluation, e.g. consume_control_arguments.
   This does not yet define automatic extraction of locals from source syntax. *)
Definition parameter_context := State(Snapshot false [] [] [] [] []) [].
Definition compile_expression check origin e := expand_control check parameter_context e origin.
Lemma parameter_context_models pred nl rho w : models pred nl rho parameter_context w.
Proof.
  split; [exists(fun _=>False); split; intros a H; contradiction|].
  split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Lemma compiled_expression_scoped check origin e : below origin(cexpr_vars e) ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))(compile_expression check origin e).
Proof. intro B; apply control_expansion_scoped; [intros x H; contradiction|exact B]. Qed.
Theorem rebound_compilation_evaluates pred (nl : nl_interpretation) rho check origin e args w pc :
  symcheck_sound check -> below origin(cexpr_vars e) ->
  formula_meaning pred rho [] (rebound_control origin(compile_expression check origin e)args)(wmem w)pc ->
  subperm pc(wperm w) -> exists v, cevaluates rho w(rebind_cexpr args e)v /\ v<>0.
Proof.
  intros Sound Bound Formula Sub.
  apply (@rebound_control_meaning pred rho origin(compile_expression check origin e)args(wmem w)pc
    (@compiled_expression_scoped check origin e Bound)) in Formula.
  destruct(@control_meaning_evaluates pred nl(parameter_valuation rho args)check parameter_context w e origin
    (fun _=>False)pc Sound(parameter_context_models pred nl(parameter_valuation rho args)w)
    ltac:(intros x H; contradiction)Bound ltac:(intros x H; contradiction)ltac:(intros x H; contradiction)
    Formula Sub ltac:(intros x H F; contradiction)) as [v [Eval True]].
  exists v; split; [apply rebind_cexpr_evaluates; exact Eval|exact True].
Qed.

(* Even if the runtime heap already caches every read, consumption uses the
   canonical compiled formula and therefore still transfers its footprint. *)
Theorem canonical_consume_evaluates pred nl rho cert check s w origin e args plan log Q final :
  symcheck_sound check -> PredicatePrecision.policy_sound pred cert ->
  models pred nl rho s w -> heap_wf(freeze s) -> below origin(cexpr_vars e) -> preserves_log Q ->
  consume_rebound_control pred cert check s origin(compile_expression check origin e)args plan log Q=(true,final) ->
  log_valid pred nl final ->
  exists value pc out ll lf, cevaluates rho w(rebind_cexpr args e)value /\ value<>0 /\ subperm pc(wperm w) /\
    formula_meaning pred rho [] (rebound_control origin(compile_expression check origin e)args)(wmem w)pc /\
    symbolic_models pred rho(freeze out)(PredicateConsume.transfer w pc) /\ heap_wf(freeze out) /\
    Q out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Bound Keep Run Valid.
  pose proof(@compiled_expression_scoped check origin e Bound) as Scope.
  destruct(@consume_rebound_sound pred nl rho cert check s w origin(compile_expression check origin e)args plan log Q final
    Sound Policy Model Wf Scope Keep Run Valid) as [Arity [pc [out [ll [lf [Sub [Target Rest]]]]]]].
  assert(formula_meaning pred rho [] (rebound_control origin(compile_expression check origin e)args)(wmem w)pc) as Formula.
  { apply (@rebound_control_meaning pred rho origin(compile_expression check origin e)args(wmem w)pc Scope); exact Target. }
  destruct(@rebound_compilation_evaluates pred nl rho check origin e args w pc Sound Bound Formula Sub) as [v [Eval True]].
  exists v,pc,out,ll,lf; tauto.
Qed.
