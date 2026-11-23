From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS
  PredicateConsume PredicatePrecision ResourceProduction QuantifiedAssertions QuantifiedSupport ProductionBinders
  Expand ControlExpansion BoundReadExpressions BoundReadExpansion ReadArguments MixedAssertions MixedClosure
  MixedProduction MixedConsumeCPS MixedReadExpansion.
Import ListNotations.
Set Implicit Arguments.

(* Close the entire argument tuple together with its shared resource delta.
   Closing each argument independently would duplicate witnesses/resources. *)
Definition open_arguments_nl id p := HNL id(map QFree(argument_values p))
  (quote_read_body(argument_delta p)(argument_tests p)).
Definition close_arguments_nl origin id p :=
  close_mixed origin(argument_next p-origin)(open_arguments_nl id p).
Fixpoint close_argument_paths origin id ps := match ps with
  | []=>HPhi(QAtom(QRelation(fun _=>False)[]))
  | p::ps=>HOr(close_arguments_nl origin id p)(close_argument_paths origin id ps) end.
Definition compile_arguments_nl check context env es origin id :=
  close_argument_paths origin id(expand_arguments check context env es origin).
Lemma open_arguments_nl_meaning pred nl rho env w id p pc :
  mixed_meaning pred nl rho env w(open_arguments_nl id p)pc <->
  nl id(terms_denote rho(argument_values p))w /\heap_meaning pred rho(argument_delta p)(wmem w)pc /\argument_holds rho p.
Proof.
  unfold open_arguments_nl; cbn[mixed_meaning]; rewrite eval_free_terms,quote_read_body_meaning; reflexivity.
Qed.
Lemma open_arguments_nl_bounded n id p :
  below n(flat_map resource_vars(argument_delta p)) ->arguments_bounded n p ->below n(hformula_vars(open_arguments_nl id p)).
Proof.
  intros Heap[Values Tests]; unfold open_arguments_nl; cbn[hformula_vars].
  rewrite free_term_vars,quote_read_body_vars; apply below_app; split; [exact Values|]. apply below_app; auto.
Qed.
Lemma closed_arguments_nl_meaning pred nl rho w origin id p pc :
  origin<=argument_next p ->below(argument_next p)(hformula_vars(open_arguments_nl id p)) ->
  mixed_meaning pred nl rho[]w(close_arguments_nl origin id p)pc <->
  exists rho',agrees_below origin rho rho' /\nl id(terms_denote rho'(argument_values p))w /\
    heap_meaning pred rho'(argument_delta p)(wmem w)pc /\argument_holds rho' p.
Proof.
  intros Le Bound; unfold close_arguments_nl; rewrite close_mixed_meaning by
    (replace(origin+(argument_next p-origin))with(argument_next p)by lia; exact Bound).
  unfold expanded_mixed_meaning; setoid_rewrite open_arguments_nl_meaning; reflexivity.
Qed.
Lemma close_argument_paths_bounded origin id ps : below origin(hformula_vars(close_argument_paths origin id ps)).
Proof.
  induction ps as[|p ps IH]; cbn; [intros z H; contradiction|].
  apply below_app; split; [apply close_mixed_bounded|exact IH].
Qed.
Lemma close_argument_paths_member pred nl rho w origin id ps pc :
  mixed_meaning pred nl rho[]w(close_argument_paths origin id ps)pc <->
  exists p,In p ps /\mixed_meaning pred nl rho[]w(close_arguments_nl origin id p)pc.
Proof.
  induction ps as[|p ps IH]; cbn[mixed_meaning close_argument_paths]; [cbn; unfold pure; firstorder|].
  rewrite IH; split.
  - intros[H|[q[Member H]]]; [exists p|exists q]; cbn; auto.
  - intros[q[[<-|Member]H]]; [left; exact H|right; exists q; auto].
Qed.
Theorem compiled_arguments_nl_evaluate pred nl rho check context w env es origin id po pc :
  symcheck_sound check ->models pred nl rho context w ->bounded_state origin context ->
  arguments_scoped(length env)es ->below origin(terms_vars env) ->below origin(arguments_vars es) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc ->
  subperm pc(wperm w) ->disjoint pc po ->
  exists values,arguments_evaluate rho(map(denote rho)env)w es values /\nl id values w.
Proof.
  intros Sound Model State Scope Env Expr Heap Subo Meaning Subc Separate.
  apply close_argument_paths_member in Meaning as[p[Member Meaning]].
  destruct(@expand_arguments_bounded es check context env origin p State Env Expr Member)as[Le[ExpandedBound PathBound]].
  assert(below(argument_next p)(hformula_vars(open_arguments_nl id p)))as Bound.
  { apply open_arguments_nl_bounded; [|exact PathBound].
    pose proof(bound_h ExpandedBound)as H; change(below(argument_next p)(flat_map resource_vars
      (argument_delta p++h(freeze context))))in H.
    rewrite flat_map_app in H; apply below_app in H; exact(proj1 H). }
  apply(@closed_arguments_nl_meaning pred nl rho w origin id p pc Le Bound)in Meaning.
  destruct Meaning as[rho'[Agree[NL[Delta Tests]]]].
  assert(models pred nl rho' context w)as Model'.
  { apply(@snapshot_agree pred nl rho rho'(freeze context)w(bounded_agreement State Agree)); exact Model. }
  assert(heap_meaning pred rho'(h(freeze context))(wmem w)po)as Heap'.
  { apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Heap. }
  assert(models pred nl rho'(argument_state context p)w)as Expanded.
  { apply produce_resources_sound; [exact Model'|]. exists po,pc; tauto. }
  exists(terms_denote rho'(argument_values p)); split; [|exact NL].
  apply(@arguments_evaluate_below_agree es env origin rho rho' w _ Scope Env Expr Agree).
  exact(@expand_arguments_correct es pred nl rho' check context w env origin p Sound Member Tests Expanded).
Qed.

Definition singleton_argument_path p := ArgumentPath[expanded_value(path_out p)](expanded_next(path_out p))
  (expanded_delta(path_out p))(path_tests p).
Lemma expand_arguments_singleton check context env e origin :
  expand_arguments check context env[e]origin=
  map singleton_argument_path(expand_bound_control check context env e origin).
Proof.
  cbn[expand_arguments]; induction(expand_bound_control check context env e origin)as[|p ps IH]; cbn in *; [reflexivity|].
  rewrite IH; unfold prepend_argument,singleton_argument_path; cbn; rewrite app_nil_r; reflexivity.
Qed.
Theorem compile_arguments_singleton check context env e origin id :
  compile_arguments_nl check context env[e]origin id=compile_bound_nl check context env e origin id.
Proof.
  unfold compile_arguments_nl,compile_bound_nl; rewrite expand_arguments_singleton.
  induction(expand_bound_control check context env e origin)as[|p ps IH]; cbn[map close_argument_paths close_read_paths];
    [reflexivity|rewrite IH; reflexivity].
Qed.

Definition produce_arguments_nl check context env es origin id s n log Q :=
  produce_mixed check s(compile_arguments_nl check context env es origin id)n log Q.
Definition consume_arguments_nl pred nl cert check keep loc context env es origin id s plan log Q :=
  consume_mixed pred nl cert check keep loc s(compile_arguments_nl check context env es origin id)plan log Q.
Lemma produce_arguments_nl_keeps check context env es origin id s n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(produce_arguments_nl check context env es origin id s n log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Lemma consume_arguments_nl_keeps pred nl cert check keep loc context env es origin id s plan log Q :
  preserves_log Q ->forall v,In v log ->
  In v(snd(consume_arguments_nl pred nl cert check keep loc context env es origin id s plan log Q)).
Proof. apply consume_mixed_keeps_log. Qed.
Theorem produce_arguments_nl_sound pred nl rho check context env es origin id s w n po pc log Q final :
  symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->origin<=n ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc ->
  subperm pc(wperm w) ->disjoint pc po ->(forall next,preserves_log(Q next)) ->
  produce_arguments_nl check context env es origin id s n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out pout ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Model Wf State Older Heap Subo Meaning Subc Separate Keep Run Valid.
  eapply produce_mixed_sound; try eassumption.
  exact(@below_mono origin n _ Older(close_argument_paths_bounded origin id _)).
Qed.
Theorem consume_arguments_nl_sound pred nl rho cert check keep loc context env es origin id s w po plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  models pred nl rho context w ->bounded_state origin context ->arguments_scoped(length env)es ->
  below origin(terms_vars env) ->below origin(arguments_vars es) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  (forall pc,subperm pc(wperm w) ->mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc ->disjoint pc po) ->
  preserves_log Q ->consume_arguments_nl pred nl cert check keep loc context env es origin id s plan log Q=(true,final) ->
  log_valid pred nl final ->
  exists values pc out ll lf,arguments_evaluate rho(map(denote rho)env)w es values /\nl id values w /\
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w(compile_arguments_nl check context env es origin id)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Context State Scope Env Expr Heap Subo Private Keep Run Valid.
  destruct(@consume_mixed_sound pred nl rho cert check keep loc s w _ plan log Q final Sound Policy Model Wf Keep Run Valid)
    as[pc[out[ll[lf[Sub[Meaning Rest]]]]]].
  destruct(@compiled_arguments_nl_evaluate pred nl rho check context w env es origin id po pc Sound Context State
    Scope Env Expr Heap Subo Meaning Sub(Private pc Sub Meaning))as[values[Eval NL]].
  exists values,pc,out,ll,lf; tauto.
Qed.
