From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision ResourceFilter StorageConsume ConsumeSplit ConsumeFrame Consolidate ConditionalConsume
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds WriteBounds ConsumeBounds
  MixedAssertions MixedMatching MixedConsumeCPS.
Import ListNotations.
Set Implicit Arguments.

Lemma mixed_finish_nl_bounded n keep out : answer_bounded n out ->answer_bounded n(mixed_finish_nl keep out).
Proof.
  intros[Bs[Bh Bo]]; split; [exact Bs|]. split; [apply filtered_resources_bounded,Bh|intros x H; contradiction].
Qed.
Theorem consume_mixed_pending_bounded_congruence f : forall n pred cert check s hs os pending log K K',
  bounded_state n s ->below n(flat_map resource_vars hs) ->below n(flat_map resource_vars os) ->
  below n(mixed_control_vars f) ->(forall seen out,answer_bounded n out ->K seen out=K' seen out) ->
  consume_mixed_pending pred cert check s hs os f pending log K=consume_mixed_pending pred cert check s hs os f pending log K'.
Proof.
  induction f as[body|atom body|a IHa b IHb|t a IHa b IHb];
    intros n pred cert check s hs os pending log K K' Bs Bh Bo Bf Equal; cbn in Bf|-*.
  - apply(@consume_control_bounded_congruence body n); auto.
  - apply below_app in Bf as[Ba Bf]; apply(@consume_control_bounded_congruence body n); auto.
  - apply below_app in Bf as[Ba Bb]; apply(IHa n); auto.
    intros seen out[Be[Bh' Bo']]; apply(IHb n); auto.
  - apply below_app in Bf as[Bt Bf]; apply below_app in Bf as[Ba Bb].
    apply branch_pointwise; intro l; [apply(IHa n)|apply(IHb n)]; auto;
      apply ProductionBounds.assume_bounded; auto; apply ProductionBounds.truthy_bounded; exact Bt.
Qed.
Theorem consume_mixed_bounded_congruence pred nl cert check keep loc s f plan log Q Q' n :
  bounded_state n s ->below n(hformula_vars f) ->below n(plan_vars plan) ->
  (forall out l,bounded_state n out ->Q out l=Q' out l) ->
  consume_mixed pred nl cert check keep loc s f plan log Q=consume_mixed pred nl cert check keep loc s f plan log Q'.
Proof.
  intros Bs Bf Bp Equal; unfold consume_mixed,check_mixed_plan; cbn[addcheck].
  destruct(normalize_mixed[]f plan)as[chosen|]eqn:Choice; [|reflexivity].
  unfold consume_mixed_control; apply(@consume_mixed_pending_bounded_congruence chosen n).
  - apply consolidate_bounded; exact Bs.
  - apply bound_h,consolidate_bounded; exact Bs.
  - apply bound_hopt,consolidate_bounded; exact Bs.
  - exact(@normalize_mixed_bounded f[]plan chosen n ltac:(intros x H; contradiction)Bf Bp Choice).
  - intros seen out B; apply Equal,finish_consume_bounded; destruct seen; [apply mixed_finish_nl_bounded|]; exact B.
Qed.
Theorem consume_mixed_sound_bounded pred nl rho cert check keep loc s w f plan n log Q final :
  symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
  bounded_state n s ->below n(hformula_vars f) ->below n(plan_vars plan) ->preserves_log Q ->
  consume_mixed pred nl cert check keep loc s f plan log Q=(true,final) ->log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc(wperm w) /\mixed_meaning pred nl rho[]w f pc /\
    symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\bounded_state n out /\
    Q out local_log=(true,after_log) /\log_valid pred nl local_log /\log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Bs Bf Bp Keep Run Valid.
  assert(consume_mixed pred nl cert check keep loc s f plan log Q=
    consume_mixed pred nl cert check keep loc s f plan log(bounded_continuation n Q))as Eq.
  { eapply consume_mixed_bounded_congruence; [exact Bs|exact Bf|exact Bp|].
    intros out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity. }
  rewrite Eq in Run.
  destruct(@consume_mixed_sound pred nl rho cert check keep loc s w f plan log(bounded_continuation n Q)final
    Sound Policy Model Wf(bounded_continuation_keeps n Keep)Run Valid)
    as[pc[out[ll[lf[Sub[Target[Frame[Wo[End[Vl Vf]]]]]]]]]].
  unfold bounded_continuation in End; destruct(state_boundb n out)eqn:B; [|discriminate].
  apply state_boundb_spec in B; exists pc,out,ll,lf; tauto.
Qed.
