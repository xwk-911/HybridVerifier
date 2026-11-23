From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds
  ResourceProduction Expand ExpandProduce ElaborationClosure.
Import ListNotations.
Set Implicit Arguments.

Lemma close_term_bounded t start : below start(qterm_vars(close_term start t)).
Proof.
  induction t as [v|x|op a IH|op a IHa b IHb]; cbn.
  - intros z H; contradiction.
  - change (below start(qterm_vars(if Nat.ltb x start then QFree(Sym x) else QBound(x-start)))).
    destruct(Nat.ltb x start) eqn:Less; cbn; [intros z [<-|[]]; apply Nat.ltb_lt,Less|intros z H; contradiction].
  - exact IH.
  - apply below_app; auto.
Qed.
Lemma close_terms_bounded ts start : below start(flat_map qterm_vars(map(close_term start)ts)).
Proof.
  induction ts as [|t ts IH]; cbn; [intros x H; contradiction|]. apply below_app; split; [apply close_term_bounded|exact IH].
Qed.
Lemma close_resource_bounded r start : below start(qformula_vars(close_resource start r)).
Proof.
  destruct r as [[a T [v|]]|id ts]; cbn.
  - apply below_app; split; apply close_term_bounded.
  - apply close_term_bounded.
  - apply close_terms_bounded.
Qed.
Lemma close_body_bounded rs start value : below start(qformula_vars(close_body start rs value)).
Proof.
  induction rs as [|r rs IH]; cbn.
  - rewrite app_nil_r; apply close_term_bounded.
  - apply below_app; split; [apply close_resource_bounded|exact IH].
Qed.
Lemma bind_exists_vars count f : qformula_vars(bind_exists count f)=qformula_vars f.
Proof. induction count; cbn; auto. Qed.
Lemma closed_expansion_bounded start out : below start(qformula_vars(closed_expansion start out)).
Proof. unfold closed_expansion; rewrite bind_exists_vars; apply close_body_bounded. Qed.
Definition expansion_scoped start out := start<=expanded_next out /\
  below(expanded_next out)(flat_map resource_vars(expanded_delta out)++term_vars(expanded_value out)).
Theorem actual_expansion_scoped e check s start out :
  bounded_state start s -> below start(expr_vars e) -> expand_expr check s e start=Some out -> expansion_scoped start out.
Proof.
  intros Bs Be Run; destruct (@expand_expr_bounded e check s start out Bs Be Run) as [Le [Bound Value]].
  split; [exact Le|]. apply below_app; split; [|exact Value].
  pose proof (bound_h Bound) as Resources.
  change (below(expanded_next out)(flat_map resource_vars(expanded_delta out++h(freeze s)))) in Resources.
  rewrite flat_map_app in Resources; apply below_app in Resources; tauto.
Qed.
Definition produce_elaborated check s origin expansion n log Q :=
  produce_assertion check s (closed_expansion origin expansion) n log Q.
Definition consume_elaborated pred cert check s origin expansion plan log Q :=
  consume_assertion pred cert check s (closed_expansion origin expansion) plan log Q.
Lemma produce_elaborated_keeps_log check s origin expansion n log Q :
  (forall next, preserves_log(Q next)) -> forall v, In v log ->
  In v (snd(produce_elaborated check s origin expansion n log Q)).
Proof. apply produce_assertion_keeps_log. Qed.
Lemma consume_elaborated_keeps_log pred cert check s origin expansion plan log Q :
  preserves_log Q -> forall v, In v log -> In v (snd(consume_elaborated pred cert check s origin expansion plan log Q)).
Proof. apply consume_assertion_keeps_log. Qed.
Theorem produce_elaborated_sound pred nl rho check s w origin expansion n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  origin<=n -> expansion_scoped origin expansion ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  expanded_pure_meaning pred rho origin expansion (wmem w) pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log(Q next)) -> produce_elaborated check s origin expansion n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out pout ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\ heap_wf(freeze out) /\
    heap_meaning pred rho' (h(freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Older [Le Scoped] Heap Subo Target Subc D Keep Run Valid.
  assert (formula_meaning pred rho [] (closed_expansion origin expansion) (wmem w) pc) as Compiled.
  { apply (@closed_expansion_meaning pred rho origin expansion (wmem w) pc Le Scoped); exact Target. }
  exact (@produce_assertion_sound pred nl rho check s w (closed_expansion origin expansion) n po pc log Q final
    Sound Model Wf Bs (@below_mono origin n _ Older (closed_expansion_bounded origin expansion)) Heap Subo Compiled Subc D Keep Run Valid).
Qed.
Theorem consume_elaborated_sound pred nl rho cert check s w origin expansion plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  expansion_scoped origin expansion -> preserves_log Q ->
  consume_elaborated pred cert check s origin expansion plan log Q=(true,final) -> log_valid pred nl final ->
  exists pc out ll lf,
    subperm pc (wperm w) /\ expanded_pure_meaning pred rho origin expansion (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\ heap_wf(freeze out) /\
    Q out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf [Le Scoped] Keep Run Valid.
  destruct (@consume_assertion_sound_wf pred nl rho cert check s w (closed_expansion origin expansion) plan log Q final
    Sound Policy Model Wf Keep Run Valid) as [pc [out [ll [lf [Sub [Target Rest]]]]]].
  exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
  apply (@closed_expansion_meaning pred rho origin expansion (wmem w) pc Le Scoped); exact Target.
Qed.
