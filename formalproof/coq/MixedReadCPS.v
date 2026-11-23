From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  MixedAssertions MixedProduction MixedConsumeCPS BoundReadExpressions MixedReadExpansion.
Import ListNotations.
Set Implicit Arguments.

(* The compilation context and origin are fixed at the assertion boundary.
   Neither wrapper reruns elaboration against the runtime consumer state. *)
Definition produce_bound_nl check context env e origin id s n log Q :=
  produce_mixed check s(compile_bound_nl check context env e origin id)n log Q.
Definition consume_bound_nl pred nl cert check keep loc context env e origin id s plan log Q :=
  consume_mixed pred nl cert check keep loc s(compile_bound_nl check context env e origin id)plan log Q.
Lemma produce_bound_nl_keeps check context env e origin id s n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(produce_bound_nl check context env e origin id s n log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Lemma consume_bound_nl_keeps pred nl cert check keep loc context env e origin id s plan log Q :
  preserves_log Q ->forall v,In v log ->
  In v(snd(consume_bound_nl pred nl cert check keep loc context env e origin id s plan log Q)).
Proof. apply consume_mixed_keeps_log. Qed.

Theorem produce_bound_nl_sound pred nl rho check context env e origin id s w n po pc log Q final :
  symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->origin<=n ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  mixed_meaning pred nl rho[]w(compile_bound_nl check context env e origin id)pc ->
  subperm pc(wperm w) ->disjoint pc po ->(forall next,preserves_log(Q next)) ->
  produce_bound_nl check context env e origin id s n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out pout ll lf,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Model Wf State Older Heap Subo Meaning Subc Separate Keep Run Valid.
  eapply produce_mixed_sound; try eassumption.
  exact(@below_mono origin n _ Older(close_read_paths_bounded origin id _)).
Qed.

(* Ambient private stores are not part of the assertion's transferred delta.
   This is an explicit footprint condition, to be discharged by the source
   context construction; it is not an assumption that compilation is sound. *)
Theorem consume_bound_nl_sound pred nl rho cert check keep loc context env e origin id s w po plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  models pred nl rho context w ->bounded_state origin context ->bound_expr_scoped(length env)e ->
  below origin(terms_vars env) ->below origin(bound_expr_vars e) ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  (forall pc,subperm pc(wperm w) ->mixed_meaning pred nl rho[]w(compile_bound_nl check context env e origin id)pc ->disjoint pc po) ->
  preserves_log Q ->consume_bound_nl pred nl cert check keep loc context env e origin id s plan log Q=(true,final) ->
  log_valid pred nl final ->
  exists value pc out ll lf,bound_evaluates rho(map(denote rho)env)w e value /\nl id[value]w /\
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w(compile_bound_nl check context env e origin id)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Context State Scope Env Expr Heap Subo Private Keep Run Valid.
  destruct(@consume_mixed_sound pred nl rho cert check keep loc s w _ plan log Q final Sound Policy Model Wf Keep Run Valid)
    as[pc[out[ll[lf[Sub[Meaning Rest]]]]]].
  destruct(@compiled_bound_nl_evaluates pred nl rho check context w env e origin id po pc Sound Context State
    Scope Env Expr Heap Subo Meaning Sub(Private pc Sub Meaning))as[value[Eval NL]].
  exists value,pc,out,ll,lf; tauto.
Qed.
