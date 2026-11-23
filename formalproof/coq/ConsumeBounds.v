From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision ResourceFilter StorageConsume ConsumeSplit ConsumeFrame Consolidate
  ConditionalConsume QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds WriteBounds.
Import ListNotations.
Set Implicit Arguments.

Lemma extract_pred_subset check ps id ts hs rest : extract_pred check ps id ts hs = Some rest ->
  forall r, In r rest -> In r hs.
Proof.
  revert rest; induction hs as [|x hs IH]; intros rest E r H; [discriminate|].
  cbn [extract_pred] in E.
  destruct (match x with Storage _ => false | Predicate id' us => Nat.eqb id id' && check ps (sprop_terms_eq ts us) end) eqn:Match.
  - inversion E; subst; right; exact H.
  - destruct (extract_pred check ps id ts hs) as [tail|] eqn:T; [|discriminate].
    inversion E; subst; destruct H as [<-|H]; [left; reflexivity|right; eapply IH; eauto].
Qed.
Lemma heap_rem_pred_bounded n hs check ps id ts : below n (flat_map resource_vars hs) ->
  below n (flat_map resource_vars (fst (heap_rem_pred check ps id ts hs))).
Proof.
  intros B; unfold heap_rem_pred; destruct (extract_pred check ps id ts hs) as [rest|] eqn:E;
    cbn; intros x H; [|contradiction].
  apply in_flat_map in H as [r [Hr Hx]]; apply B,in_flat_map; exists r; split; [eapply extract_pred_subset; eauto|exact Hx].
Qed.
Definition answer_bounded n out := bounded_state n (eval_state out) /\
  below n (flat_map resource_vars (remaining_h out)) /\ below n (flat_map resource_vars (remaining_opt out)).
Lemma finish_consume_bounded n out : answer_bounded n out -> bounded_state n (finish_consume out).
Proof. intros [Bs [Bh Bo]]; apply with_heaps_bounded; assumption. Qed.
Lemma split_storage_bounded n pred check s hs os d log out :
  bounded_state n s -> below n (flat_map resource_vars hs) -> below n (flat_map resource_vars os) ->
  split_storage pred check s hs os d log = Consumed out -> answer_bounded n out.
Proof.
  intros Bs Bh Bo; unfold split_storage.
  pose proof (@rem_access_bounded n hs (isHybrid (freeze s)) check (pi (freeze s)) d Bh) as Bh'.
  pose proof (@rem_access_bounded n os true check (pi (freeze s)) d Bo) as Bo'.
  destruct (rem_access (isHybrid (freeze s)) check (pi (freeze s)) d hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (rem_access true check (pi (freeze s)) d os) as [os' b2];
    destruct b1,b2; intro E; inversion E; subst; unfold answer_bounded; cbn in *; tauto.
Qed.
Lemma split_predicate_bounded n pred cert check s hs os id ts log out :
  bounded_state n s -> below n (flat_map resource_vars hs) -> below n (flat_map resource_vars os) ->
  split_predicate pred cert check s hs os id ts log = Consumed out -> answer_bounded n out.
Proof.
  intros Bs Bh Bo; unfold split_predicate.
  pose proof (@heap_rem_pred_bounded n hs check (pi (freeze s)) id ts Bh) as Bh'.
  pose proof (@heap_rem_pred_bounded n os check (pi (freeze s)) id ts Bo) as Bo'.
  destruct (heap_rem_pred check (pi (freeze s)) id ts hs) as [hs' b1];
    destruct (isHybrid (freeze s));
    destruct (heap_rem_pred check (pi (freeze s)) id ts os) as [os' b2];
    destruct b1,b2; destruct (cert id ts); intro E; inversion E; subst;
    unfold answer_bounded; cbn in *; repeat split; auto; intros x H; contradiction.
Qed.
Theorem consume_split_bounded f : forall n pred cert check s hs os log out,
  bounded_state n s -> below n (flat_map resource_vars hs) -> below n (flat_map resource_vars os) ->
  below n (spine_vars f) -> consume_split pred cert check s hs os f log = Consumed out -> answer_bounded n out.
Proof.
  induction f as [|P|r|a IHa b IHb]; intros n pred cert check s hs os log out Bs Bh Bo Bf Run; cbn in Run,Bf.
  - inversion Run; subst; unfold answer_bounded; cbn; tauto.
  - inversion Run; subst; unfold answer_bounded; cbn; split; [|auto].
    change (bounded_state n (assume s P)); apply ProductionBounds.assume_bounded; assumption.
  - destruct r as [d|id ts].
    + exact (@split_storage_bounded n pred check s hs os d log out Bs Bh Bo Run).
    + exact (@split_predicate_bounded n pred cert check s hs os id ts log out Bs Bh Bo Run).
  - apply below_app in Bf as [Ba Bb].
    destruct (consume_split pred cert check s hs os a log) as [first|failed] eqn:A; [|discriminate].
    destruct (IHa n pred cert check s hs os log first Bs Bh Bo Ba A) as [B1 [Bh1 Bo1]].
    exact (IHb n pred cert check (eval_state first) (remaining_h first) (remaining_opt first) (consume_log first) out B1 Bh1 Bo1 Bb Run).
Qed.
Fixpoint control_vars f := match f with
  | FSpine a => spine_vars a | FSequence a b => control_vars a ++ control_vars b
  | FConditional t a b => term_vars t ++ control_vars a ++ control_vars b end.
Theorem consume_control_bounded_congruence f : forall n pred cert check s hs os log K K',
  bounded_state n s -> below n (flat_map resource_vars hs) -> below n (flat_map resource_vars os) ->
  below n (control_vars f) -> (forall out, answer_bounded n out -> K out = K' out) ->
  consume_control pred cert check s hs os f log K = consume_control pred cert check s hs os f log K'.
Proof.
  induction f as [a|a IHa b IHb|t a IHa b IHb];
    intros n pred cert check s hs os log K K' Bs Bh Bo Bf Equal; cbn in Bf |- *.
  - destruct (consume_split pred cert check s hs os a log) as [out|failed] eqn:Run; [|reflexivity].
    apply Equal; exact (@consume_split_bounded a n pred cert check s hs os log out Bs Bh Bo Bf Run).
  - apply below_app in Bf as [Ba Bb]; apply (IHa n); auto.
    intros out [Be [Bh' Bo']]; apply (IHb n); auto.
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    apply branch_pointwise; intro l; [apply (IHa n)|apply (IHb n)]; auto;
      apply ProductionBounds.assume_bounded; auto; apply ProductionBounds.truthy_bounded; exact Bt.
Qed.
Fixpoint plan_vars plan := match plan with
  | PlanAtom => [] | PlanSep a b | PlanIf a b => plan_vars a ++ plan_vars b
  | PlanLeft a | PlanRight a => plan_vars a
  | PlanWitness w p => qterm_vars w ++ plan_vars p end.
Theorem normalize_control_bounded f : forall env plan out n,
  below n (terms_vars env) -> below n (qformula_vars f) -> below n (plan_vars plan) ->
  normalize_control env f plan = Some out -> below n (control_vars out).
Proof.
  induction f as [|a|a IHa b IHb|a IHa b IHb|a IH|t a IHa b IHb];
    intros env plan out n Be Bf Bp E; destruct plan; cbn in E,Bf,Bp; try discriminate.
  - inversion E; subst; intros x H; contradiction.
  - destruct (resolve_atom env a) as [f|] eqn:A; [|discriminate].
    inversion E; subst; exact (@resolve_atom_bounded a env n f Be Bf A).
  - apply below_app in Bf as [Ba Bb]; apply below_app in Bp as [Bpa Bpb].
    destruct (normalize_control env a plan1) as [fa|] eqn:A; [|discriminate].
    destruct (normalize_control env b plan2) as [fb|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split.
    + exact (IHa env plan1 fa n Be Ba Bpa A).
    + exact (IHb env plan2 fb n Be Bb Bpb B).
  - apply below_app in Bf as [Ba Bb]; exact (IHa env plan out n Be Ba Bp E).
  - apply below_app in Bf as [Ba Bb]; exact (IHb env plan out n Be Bb Bp E).
  - apply below_app in Bp as [Bw Bp].
    destruct (resolve_term env witness) as [t|] eqn:W; [|discriminate].
    apply (IH (t::env) plan out n); auto. cbn; apply below_app; split; [exact (@resolve_term_bounded witness env n t Be Bw W)|exact Be].
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb]; apply below_app in Bp as [Bpa Bpb].
    destruct (resolve_term env t) as [t'|] eqn:T; [|discriminate].
    destruct (normalize_control env a plan1) as [fa|] eqn:A; [|discriminate].
    destruct (normalize_control env b plan2) as [fb|] eqn:B; [|discriminate].
    inversion E; subst; cbn; apply below_app; split; [exact (@resolve_term_bounded t env n t' Be Bt T)|].
    apply below_app; split.
    + exact (IHa env plan1 fa n Be Ba Bpa A).
    + exact (IHb env plan2 fb n Be Bb Bpb B).
Qed.
Theorem consume_assertion_bounded_congruence pred cert check s f plan log Q Q' n :
  bounded_state n s -> below n (qformula_vars f) -> below n (plan_vars plan) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  consume_assertion pred cert check s f plan log Q = consume_assertion pred cert check s f plan log Q'.
Proof.
  intros Bs Bf Bp Equal; unfold consume_assertion; cbn [addcheck].
  destruct (normalize_control [] f plan) as [chosen|] eqn:E; [|reflexivity].
  unfold consume_control_cps; cbn [addcheck].
  apply (@consume_control_bounded_congruence chosen n).
  - apply consolidate_bounded; exact Bs.
  - apply bound_h,consolidate_bounded; exact Bs.
  - apply bound_hopt,consolidate_bounded; exact Bs.
  - exact (@normalize_control_bounded f [] plan chosen n ltac:(intros x H; contradiction) Bf Bp E).
  - intros out B; apply Equal,finish_consume_bounded,B.
Qed.
