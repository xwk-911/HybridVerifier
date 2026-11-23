From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds
  ResourceProduction Expand ExpandProduce ElaborationClosure ElaborationInterface ControlExpansion.
Import ListNotations.
Set Implicit Arguments.

Definition test_and a b := if Nat.eqb a 0 then 0 else b.
Fixpoint tests_value ts value := match ts with
  | []=>value | t::ts=>Binary test_and t (tests_value ts value) end.
Lemma tests_value_meaning ts : forall rho value,
  denote rho(tests_value ts value)<>0 <->
  Forall (fun t=>denote rho t<>0) ts /\ denote rho value<>0.
Proof.
  induction ts as [|t ts IH]; intros rho value; cbn.
  - split; [auto|tauto].
  - unfold test_and; rewrite Forall_cons_iff.
    destruct(Nat.eqb(denote rho t)0) eqn:E.
    + apply Nat.eqb_eq in E; split; [lia|tauto].
    + apply Nat.eqb_neq in E; rewrite IH; tauto.
Qed.
Lemma tests_value_bounded ts : forall n value,
  below n(flat_map term_vars ts) -> below n(term_vars value) -> below n(term_vars(tests_value ts value)).
Proof.
  induction ts as [|t ts IH]; intros n value Bt Bv; cbn in *; [exact Bv|].
  apply below_app in Bt as [T Ts]; apply below_app; split; [exact T|apply IH; auto].
Qed.
Definition assertion_path p := Expansion (tests_value(path_tests p)(expanded_value(path_out p)))
  (expanded_next(path_out p)) (expanded_delta(path_out p)).
Definition control_meaning pred rho start ps m pc := exists p,
  In p ps /\ exists rho', agrees_below start rho rho' /\
    heap_meaning pred rho' (expanded_delta(path_out p)) m pc /\
    path_holds rho' p /\ denote rho'(expanded_value(path_out p))<>0.
Definition false_formula := QAtom(QRelation (fun _=>False) []).
Fixpoint closed_control start ps := match ps with
  | []=>false_formula | p::ps=>QOr(closed_expansion start(assertion_path p))(closed_control start ps) end.
Lemma assertion_path_meaning pred rho start p m pc :
  expanded_pure_meaning pred rho start(assertion_path p) m pc <->
  exists rho', agrees_below start rho rho' /\ heap_meaning pred rho' (expanded_delta(path_out p)) m pc /\
    path_holds rho' p /\ denote rho'(expanded_value(path_out p))<>0.
Proof.
  unfold expanded_pure_meaning; cbn; setoid_rewrite tests_value_meaning; reflexivity.
Qed.
Lemma closed_control_bounded start ps : below start(qformula_vars(closed_control start ps)).
Proof.
  induction ps as [|p ps IH]; cbn; [intros x H; contradiction|].
  apply below_app; split; [exact (closed_expansion_bounded start(assertion_path p))|exact IH].
Qed.
Theorem closed_control_meaning pred rho start ps m pc :
  Forall (fun p=>expansion_scoped start(assertion_path p)) ps ->
  formula_meaning pred rho [] (closed_control start ps) m pc <-> control_meaning pred rho start ps m pc.
Proof.
  intro Scoped; induction Scoped as [|p ps [Le Bound] Scope IH].
  - cbn; unfold control_meaning, pure; split; [tauto|intros [p [[] _]]].
  - change ((formula_meaning pred rho [] (closed_expansion start(assertion_path p)) m pc \/
      formula_meaning pred rho [] (closed_control start ps) m pc) <-> control_meaning pred rho start (p::ps) m pc).
    rewrite (@closed_expansion_meaning pred rho start(assertion_path p) m pc Le Bound), assertion_path_meaning, IH.
    unfold control_meaning; cbn; split.
    + intros [P|[q [Member P]]]; [exists p|exists q]; auto.
    + intros [q [[<-|Member] P]]; [left; exact P|right; exists q; auto].
Qed.
Theorem control_expansion_scoped check s e start :
  bounded_state start s -> below start(cexpr_vars e) ->
  Forall (fun p=>expansion_scoped start(assertion_path p)) (expand_control check s e start).
Proof.
  intros Bs Be; apply Forall_forall; intros p Member.
  destruct(@expand_control_bounded e check s start p Bs Be Member) as [Le [State [Value Tests]]].
  split; [exact Le|]. apply below_app; split; cbn.
  - pose proof(bound_h State) as H; change (below(expanded_next(path_out p))
      (flat_map resource_vars(expanded_delta(path_out p)++h(freeze s)))) in H.
    rewrite flat_map_app in H; apply below_app in H; tauto.
  - apply tests_value_bounded; auto.
Qed.
(* The compiled assertion implies a defined, true evaluation in the SAME
   concrete world. Old state and newly claimed footprint must be separated;
   no resources from an unchosen branch are demanded. *)
Theorem control_meaning_evaluates pred nl rho check s w e start po pc :
  symcheck_sound check -> models pred nl rho s w -> bounded_state start s -> below start(cexpr_vars e) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po(wperm w) ->
  control_meaning pred rho start(expand_control check s e start) (wmem w) pc ->
  subperm pc(wperm w) -> disjoint pc po -> exists v, cevaluates rho w e v /\ v<>0.
Proof.
  intros Sound Model Bs Be Old Subo [p [Member [rho' [Agree [Delta [Tests True]]]]]] Subc D.
  assert(models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho'(freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert(heap_meaning pred rho'(h(freeze s))(wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho'(h(freeze s))(bounded_agreement(bound_h Bs)Agree)); exact Old. }
  assert(models pred nl rho'(expanded_state s(path_out p))w) as Expanded.
  { eapply produce_resources_sound; [exact Model'|]. exists po,pc; tauto. }
  pose proof(@expand_control_correct e pred nl rho' check s w start p Sound Member Tests Expanded) as Eval.
  exists(denote rho'(expanded_value(path_out p))); split; [|exact True].
  eapply cevaluates_agree; [|exact Eval]. intros x H; apply Agree,Be,H.
Qed.
Definition produce_control check s origin paths n log Q :=
  produce_assertion check s (closed_control origin paths) n log Q.
Definition consume_control pred cert check s origin paths plan log Q :=
  consume_assertion pred cert check s (closed_control origin paths) plan log Q.
Theorem produce_control_sound pred nl rho check s w origin paths n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s -> origin<=n ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))paths ->
  heap_meaning pred rho(h(freeze s))(wmem w)po -> subperm po(wperm w) ->
  control_meaning pred rho origin paths(wmem w)pc -> subperm pc(wperm w) -> disjoint pc po ->
  (forall next,preserves_log(Q next)) -> produce_control check s origin paths n log Q=(true,final) -> log_valid pred nl final ->
  exists rho' next out pout ll lf,
    agrees_below n rho rho' /\ n<=next /\ bounded_state next out /\ models pred nl rho' out w /\ heap_wf(freeze out) /\
    heap_meaning pred rho'(h(freeze out))(wmem w)pout /\ joins po pc pout /\
    Q next out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Model Wf Bs Older Scope Old Subo Target Subc D Keep Run Valid.
  apply (@produce_assertion_sound pred nl rho check s w(closed_control origin paths)n po pc log Q final);
    try assumption.
  - exact(@below_mono origin n _ Older (closed_control_bounded origin paths)).
  - apply (@closed_control_meaning pred rho origin paths(wmem w)pc Scope); exact Target.
Qed.
Theorem consume_control_sound pred nl rho cert check s w origin paths plan log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  Forall(fun p=>expansion_scoped origin(assertion_path p))paths -> preserves_log Q ->
  consume_control pred cert check s origin paths plan log Q=(true,final) -> log_valid pred nl final ->
  exists pc out ll lf, subperm pc(wperm w) /\ control_meaning pred rho origin paths(wmem w)pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\ heap_wf(freeze out) /\
    Q out ll=(true,lf) /\ log_valid pred nl ll /\ log_valid pred nl lf.
Proof.
  intros Sound Policy Model Wf Scope Keep Run Valid.
  destruct(@consume_assertion_sound_wf pred nl rho cert check s w(closed_control origin paths)plan log Q final
    Sound Policy Model Wf Keep Run Valid) as [pc [out [ll [lf [Sub [Target Rest]]]]]].
  exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
  apply (@closed_control_meaning pred rho origin paths(wmem w)pc Scope); exact Target.
Qed.
