From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision ResourceProduction QuantifiedSupport ProductionBinders
  MixedAssertions MixedReadExpansion MixedArgumentExpansion MixedConsumeCPS
  ReadArguments SourceArgumentCompilation SharedResourceCompilation AllocationFacts.
Import ListNotations.
Set Implicit Arguments.

(* The compilation context is frozen. The runtime state s is deliberately a
   different argument: recompiling against it could erase transferred chunks. *)
Definition consume_resource_arguments pred nl cert check keep loc context rs env es n id s plan log Q :=
  consume_mixed pred nl cert check keep loc s
    (compile_resource_arguments check context rs env es n id)plan log Q.
Lemma consume_resource_arguments_keeps pred nl cert check keep loc context rs env es n id s plan log Q :
  preserves_log Q ->forall vc,In vc log ->
  In vc(snd(consume_resource_arguments pred nl cert check keep loc context rs env es n id s plan log Q)).
Proof. apply consume_mixed_keeps_log. Qed.

Theorem shared_formula_contains_explicit pred nl rho check context rs env es n id w pc :
  mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc ->
  exists pe pd,heap_meaning pred rho rs(wmem w)pe /\subperm pe pc /\
    disjoint pe pd /\joins pe pd pc.
Proof.
  intros[pe[pd[D[J[Extra Formula]]]]]; apply quote_read_body_meaning in Extra as[Extra Tests].
  exists pe,pd; split; [exact Extra|]. split; [intros x E; apply J; left; exact E|auto].
Qed.
Theorem shared_formula_transfers_explicit_cell pred nl rho check context rs env es n id w pc a T v :
  mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc ->
  In(Storage(Cell a T v))rs ->~wperm(transfer w pc)(denote rho a).
Proof.
  intros Meaning Member.
  destruct(@shared_formula_contains_explicit pred nl rho check context rs env es n id w pc Meaning)
    as[pe[pd[Heap[Sub Rest]]]].
  destruct(@heap_resource_members pred rho rs(wmem w)pe Heap(Storage(Cell a T v))Member)
    as[pr[Subr Cell]].
  assert(pc(denote rho a))as Owned.
  { apply Sub,Subr; destruct v; destruct Cell as[N[M Foot]]; apply Foot; reflexivity. }
  intros[Before Absent]; exact(Absent Owned).
Qed.

Theorem consume_source_resource_arguments_sound pred nl rho cert check keep loc context rs env es n id s w po plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  models pred nl rho context w ->bounded_state n context ->
  below n(flat_map resource_vars rs) ->below n(terms_vars env) ->below n(arguments_vars es) ->
  arguments_scoped(length env)es ->
  heap_meaning pred rho(h(freeze context))(wmem w)po ->subperm po(wperm w) ->
  (forall pc,subperm pc(wperm w) ->
    mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc ->disjoint pc po) ->
  preserves_log Q ->
  consume_resource_arguments pred nl cert check keep loc context rs env es n id s plan log Q=(true,final) ->
  log_valid pred nl final ->
  exists pc out ll lf,
    production_frame pred rho context w rs /\source_argument_nl nl rho env w es id /\
    subperm pc(wperm w) /\mixed_meaning pred nl rho [] w(compile_resource_arguments check context rs env es n id)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    (forall a T v,In(Storage(Cell a T v))rs ->~wperm(transfer w pc)(denote rho a)) /\
    Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Context State Resources Env Vars Scope Heap Subo Private Keep Run Valid.
  destruct(@consume_mixed_sound pred nl rho cert check keep loc s w
    (compile_resource_arguments check context rs env es n id)plan log Q final
    Sound Policy Model Wf Keep Run Valid)
    as[pc[out[ll[lf[Sub[Meaning[After[Wout[Next[VL VF]]]]]]]]]].
  destruct(@compiled_resource_arguments_source pred nl rho check context w rs env es n id pc po
    Sound Context State Resources Env Vars Scope Heap Subo Meaning Sub(Private pc Sub Meaning))as[Frame Source].
  exists pc,out,ll,lf; split; [exact Frame|]. split; [exact Source|]. split; [exact Sub|].
  split; [exact Meaning|]. split; [exact After|]. split; [exact Wout|]. split.
  - intros a T v Member; eapply shared_formula_transfers_explicit_cell; eassumption.
  - auto.
Qed.
