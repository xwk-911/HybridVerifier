From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  MixedAssertions MixedProduction MixedConsumeCPS MixedClosure.
Import ListNotations.
Set Implicit Arguments.

(* One frozen whole-formula expansion, shared by producer and consumer.
   f may already contain source binders, NL binders and shared fresh reads.
   This adapter does not claim to implement the remaining source elaborator. *)
Definition produce_closed_mixed check s origin count f n log Q :=
  produce_mixed check s(close_mixed origin count f)n log Q.
Definition consume_closed_mixed pred nl cert check keep loc s origin count f plan log Q :=
  consume_mixed pred nl cert check keep loc s(close_mixed origin count f)plan log Q.
Definition well_formed_closed_mixed check s origin count f n log Q :=
  well_formed_mixed check s(close_mixed origin count f)n log Q.
Lemma produce_closed_mixed_keeps check s origin count f n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(produce_closed_mixed check s origin count f n log Q)).
Proof. apply produce_mixed_keeps_log. Qed.
Lemma consume_closed_mixed_keeps pred nl cert check keep loc s origin count f plan log Q :
  preserves_log Q ->forall v,In v log ->
  In v(snd(consume_closed_mixed pred nl cert check keep loc s origin count f plan log Q)).
Proof. apply consume_mixed_keeps_log. Qed.
Lemma well_formed_closed_mixed_keeps check s origin count f n log Q :
  (forall next,preserves_log(Q next)) ->forall v,In v log ->
  In v(snd(well_formed_closed_mixed check s origin count f n log Q)).
Proof. apply well_formed_mixed_keeps_log. Qed.

Theorem produce_closed_mixed_sound pred nl rho check s w origin count f n po pc log Q final :
  symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->origin<=n ->
  below(origin+count)(hformula_vars f) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  expanded_mixed_meaning pred nl rho origin[]w f pc ->subperm pc(wperm w) ->disjoint pc po ->
  (forall next,preserves_log(Q next)) ->
  produce_closed_mixed check s origin count f n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\
    models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Older Bf Heap Subo Meaning Subc Separate Keep Run Valid.
  apply(@produce_mixed_sound pred nl rho check s w(close_mixed origin count f)n po pc log Q final);
    try assumption.
  - exact(@below_mono origin n _ Older(close_mixed_bounded origin count f)).
  - apply(close_mixed_meaning pred nl rho origin count[]w f pc Bf); exact Meaning.
Qed.
Theorem consume_closed_mixed_sound pred nl rho cert check keep loc s w origin count f plan log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  below(origin+count)(hformula_vars f) ->preserves_log Q ->
  consume_closed_mixed pred nl cert check keep loc s origin count f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc(wperm w) /\expanded_mixed_meaning pred nl rho origin[]w f pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
    Q out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Bf Keep Run Valid.
  destruct(@consume_mixed_sound pred nl rho cert check keep loc s w(close_mixed origin count f)plan log Q final
    Sound Policy Model Wf Keep Run Valid)as[pc[out[ll[lf[Sub[Meaning Rest]]]]]].
  exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
  apply(close_mixed_meaning pred nl rho origin count[]w f pc Bf); exact Meaning.
Qed.
Theorem well_formed_closed_mixed_sound pred nl rho check s w origin count f n po pc log Q final :
  symcheck_sound check ->models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->origin<=n ->
  below(origin+count)(hformula_vars f) ->
  heap_meaning pred rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
  expanded_mixed_meaning pred nl rho origin[]w f pc ->subperm pc(wperm w) ->disjoint pc po ->
  (forall next,preserves_log(Q next)) ->
  well_formed_closed_mixed check s origin count f n log Q=(true,final) ->log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\n<=next /\bounded_state next out /\
    models pred nl rho' out w /\heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
    Q next out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Older Bf Heap Subo Meaning Subc Separate Keep Run Valid.
  apply(@well_formed_mixed_sound pred nl rho check s w(close_mixed origin count f)n po pc log Q final);
    try assumption.
  - exact(@below_mono origin n _ Older(close_mixed_bounded origin count f)).
  - apply(close_mixed_meaning pred nl rho origin count[]w f pc Bf); exact Meaning.
Qed.
