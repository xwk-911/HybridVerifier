From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
  Expand ControlExpansion AliasControl BoundReadExpressions BoundReadExpansion MixedAssertions MixedClosure.
Import ListNotations.
Set Implicit Arguments.

(* Freeze a path's actual resource delta and NL value together, before closing
   fresh witnesses. Recompiling against the consumer's heap is not permitted. *)
Definition quote_resource r := match r with
  | Storage(Cell a T v)=>QAtom(QData(QFree a)T(option_map QFree v))
  | Predicate id ts=>QAtom(QPredicate id(map QFree ts)) end.
Fixpoint quote_read_body rs tests := match rs with
  | []=>QAtom(QRelation(fun vs=>Forall(fun v=>v<>0)vs)(map QFree tests))
  | r::rs=>QSep(quote_resource r)(quote_read_body rs tests) end.
Definition open_read_nl id p := HNL id[QFree(expanded_value(path_out p))]
  (quote_read_body(expanded_delta(path_out p))(path_tests p)).
Definition close_read_nl origin id p := close_mixed origin(expanded_next(path_out p)-origin)(open_read_nl id p).
Fixpoint close_read_paths origin id ps := match ps with
  | []=>HPhi(QAtom(QRelation(fun _=>False)[]))
  | p::ps=>HOr(close_read_nl origin id p)(close_read_paths origin id ps) end.
Definition compile_bound_nl check context env e origin id :=
  close_read_paths origin id(expand_bound_control check context env e origin).

Lemma quote_resource_meaning pred rho env r m pc :
  formula_meaning pred rho env(quote_resource r)m pc <->resource_meaning pred rho r m pc.
Proof. destruct r as[[a T[v|]]|id ts]; cbn; try reflexivity; rewrite eval_free_terms; reflexivity. Qed.
Lemma quote_resource_vars r : qformula_vars(quote_resource r)=resource_vars r.
Proof. destruct r as[[a T[v|]]|id ts]; cbn; try reflexivity; [rewrite app_nil_r; reflexivity|apply free_term_vars]. Qed.
Lemma quote_read_body_meaning rs : forall pred rho env tests m pc,
  formula_meaning pred rho env(quote_read_body rs tests)m pc <->
  heap_meaning pred rho rs m pc /\Forall(fun t=>denote rho t<>0)tests.
Proof.
  induction rs as[|r rs IH]; intros pred rho env tests m pc; cbn.
  - rewrite eval_free_terms; unfold pure,emp,terms_denote; rewrite Forall_map; tauto.
  - unfold sep; setoid_rewrite quote_resource_meaning; setoid_rewrite IH.
    split; [intros[pr[ph[D[J[R[H T]]]]]]; split; [exists pr,ph; tauto|exact T]|
      intros[[pr[ph[D[J[R H]]]]]T]; exists pr,ph; tauto].
Qed.
Lemma quote_read_body_vars rs tests :
  qformula_vars(quote_read_body rs tests)=flat_map resource_vars rs++terms_vars tests.
Proof.
  induction rs as[|r rs IH]; cbn; [apply free_term_vars|].
  rewrite quote_resource_vars,IH,app_assoc; reflexivity.
Qed.
Lemma open_read_nl_meaning pred nl rho env w id p pc :
  mixed_meaning pred nl rho env w(open_read_nl id p)pc <->
  nl id[denote rho(expanded_value(path_out p))]w /\
  heap_meaning pred rho(expanded_delta(path_out p))(wmem w)pc /\path_holds rho p.
Proof. unfold open_read_nl; cbn[mixed_meaning eval_qterms eval_qterm]; rewrite quote_read_body_meaning; reflexivity. Qed.
Lemma open_read_nl_bounded n id p :
  below n(flat_map resource_vars(expanded_delta(path_out p))) ->path_bounded n p ->
  below n(hformula_vars(open_read_nl id p)).
Proof.
  intros Heap[Value Tests]; unfold open_read_nl; cbn[hformula_vars qterm_vars flat_map].
  rewrite quote_read_body_vars,app_nil_r; apply below_app; split; [exact Value|]. apply below_app; auto.
Qed.
Lemma closed_read_nl_meaning pred nl rho w origin id p pc :
  origin<=expanded_next(path_out p) ->below(expanded_next(path_out p))(hformula_vars(open_read_nl id p)) ->
  mixed_meaning pred nl rho[]w(close_read_nl origin id p)pc <->
  exists rho',agrees_below origin rho rho' /\nl id[denote rho'(expanded_value(path_out p))]w /\
    heap_meaning pred rho'(expanded_delta(path_out p))(wmem w)pc /\path_holds rho' p.
Proof.
  intros Le Bound; unfold close_read_nl; rewrite close_mixed_meaning by(replace(origin+(expanded_next(path_out p)-origin))with(expanded_next(path_out p))by lia; exact Bound).
  unfold expanded_mixed_meaning; setoid_rewrite open_read_nl_meaning; reflexivity.
Qed.
Lemma close_read_paths_bounded origin id ps : below origin(hformula_vars(close_read_paths origin id ps)).
Proof.
  induction ps as[|p ps IH]; cbn; [intros z H; contradiction|].
  apply below_app; split; [apply close_mixed_bounded|exact IH].
Qed.
Lemma close_read_paths_member pred nl rho w origin id ps pc :
  mixed_meaning pred nl rho[]w(close_read_paths origin id ps)pc <->
  exists p,In p ps /\mixed_meaning pred nl rho[]w(close_read_nl origin id p)pc.
Proof.
  induction ps as[|p ps IH]; cbn[mixed_meaning close_read_paths]; [cbn; unfold pure; firstorder|].
  rewrite IH; split.
  - intros[H|[q[Member H]]]; [exists p|exists q]; cbn; auto.
  - intros[q[[<-|Member]H]]; [left; exact H|right; exists q; auto].
Qed.

Theorem compiled_bound_nl_evaluates pred nl rho check context w env e origin id po pc :
  symcheck_sound check ->models pred nl rho context w ->bounded_state origin context ->
  bound_expr_scoped(length env)e ->below origin(terms_vars env) ->below origin(bound_expr_vars e) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(compile_bound_nl check context env e origin id)pc ->
  subperm pc(wperm w) ->disjoint pc po ->
  exists value,bound_evaluates rho(map(denote rho)env)w e value /\nl id[value]w.
Proof.
  intros Sound Model State Scope Env Expr Heap Subo Meaning Subc Separate.
  apply close_read_paths_member in Meaning as[p[Member Meaning]].
  assert(origin<=expanded_next(path_out p) /\
    bounded_state(expanded_next(path_out p))(expanded_state context(path_out p)) /\
    path_bounded(expanded_next(path_out p))p)as[Le[ExpandedBound PathBound]].
  { unfold expand_bound_control in Member; destruct(resolve_bound_expr env e)as[resolved|]eqn:Res; [|contradiction].
    eapply expand_alias_control_bounded; [exact State|exact(@resolve_bound_expr_bounded e env resolved origin Env Expr Res)|exact Member]. }
  assert(below(expanded_next(path_out p))(hformula_vars(open_read_nl id p)))as Bound.
  { apply open_read_nl_bounded; [|exact PathBound].
    pose proof(bound_h ExpandedBound)as H; change(below(expanded_next(path_out p))(flat_map resource_vars
      (expanded_delta(path_out p)++h(freeze context))))in H.
    rewrite flat_map_app in H; apply below_app in H; exact(proj1 H). }
  apply(@closed_read_nl_meaning pred nl rho w origin id p pc Le Bound)in Meaning.
  destruct Meaning as[rho'[Agree[NL[Delta Tests]]]].
  assert(models pred nl rho' context w)as Model'.
  { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Model. }
  assert(heap_meaning pred rho'(h(freeze context))(wmem w)po)as Heap'.
  { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Heap. }
  assert(models pred nl rho'(expanded_state context(path_out p))w)as Expanded.
  { apply produce_resources_sound; [exact Model'|]. exists po,pc; tauto. }
  exists(denote rho'(expanded_value(path_out p))); split; [|exact NL].
  apply(@bound_evaluates_below_agree e env origin rho rho' w _ Scope Env Expr Agree).
  exact(@expand_bound_control_correct pred nl rho' check context w env e origin p Sound Member Tests Expanded).
Qed.
