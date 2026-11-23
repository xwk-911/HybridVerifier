From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes ReadCPS BranchCPS ConditionalEval
  PredicateConsume ResourceProduction ProduceCPS QuantifiedAssertions QuantifiedSupport ProductionBinders.
Import ListNotations.
Set Implicit Arguments.
Lemma assume_bounded n s P : bounded_state n s -> below n (prop_vars P) -> bounded_state n (assume s P).
Proof.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,assume,with_pi; cbn.
  intros Bs Bp x H; repeat rewrite in_app_iff in H.
  unfold below in Bs,Bp; repeat setoid_rewrite in_app_iff in Bs; firstorder.
Qed.
Lemma produce_chunk_bounded n s r : bounded_state n s -> below n (resource_vars r) -> bounded_state n (produce_chunk s r).
Proof.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,produce_chunk,with_heaps; cbn.
  intros Bs Br x H; repeat rewrite in_app_iff in H.
  unfold below in Bs,Br; repeat setoid_rewrite in_app_iff in Bs; firstorder.
Qed.
Lemma produce_nl_bounded n s a : bounded_state n s -> below n (terms_vars (nl_args a)) -> bounded_state n (produce_nl s a).
Proof.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,produce_nl,with_mode,with_eta; cbn.
  intros Bs Ba x H; repeat rewrite in_app_iff in H.
  unfold below in Bs,Ba; repeat setoid_rewrite in_app_iff in Bs; firstorder.
Qed.
Lemma truthy_bounded n t : below n (term_vars t) -> below n (prop_vars (truthy t)).
Proof. cbn; rewrite app_nil_r; auto. Qed.
Lemma branch_pointwise check s P Qt Qt' Qf Qf' log :
  (forall l, Qt (assume s P) l = Qt' (assume s P) l) ->
  (forall l, Qf (assume s (sprop_not P)) l = Qf' (assume s (sprop_not P)) l) ->
  BranchCPS.branch check s P Qt Qf log = BranchCPS.branch check s P Qt' Qf' log.
Proof.
  intros T F; unfold BranchCPS.branch.
  destruct (check (pi (freeze s)) (sprop_not P)); [|rewrite T];
    destruct (if check (pi (freeze s)) (sprop_not P) then (negb (isHybrid (freeze s)),log)
      else Qt' (assume s P) log) as [r l];
    try destruct (Qt' (assume s P) log) as [r' l'];
    destruct (check (pi (freeze s)) P); try reflexivity; rewrite F; reflexivity.
Qed.
Theorem produce_bounded_congruence f : forall n check s log Q Q',
  bounded_state n s -> below n (production_vars f) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  produce_cps check s f log Q = produce_cps check s f log Q'.
Proof.
  induction f as [|P|r|a body IH|a IHa b IHb|a IHa b IHb|t a IHa b IHb];
    intros n check s log Q Q' Bs Bf Equal; cbn in Bf |- *.
  - apply Equal; exact Bs.
  - apply Equal,assume_bounded; auto.
  - apply Equal,produce_chunk_bounded; auto.
  - apply below_app in Bf as [Bn Bb]. apply (IH n); auto using produce_nl_bounded.
  - apply below_app in Bf as [Ba Bb]. apply (IHa n); auto.
    intros out l Bo; apply (IHb n); auto.
  - apply below_app in Bf as [Ba Bb]. rewrite (IHa n check s log Q Q' Bs Ba Equal).
    destruct (produce_cps check s a log Q') as [ra la]. rewrite (IHb n check s la Q Q' Bs Bb Equal); reflexivity.
  - apply below_app in Bf as [Bt Bf]; apply below_app in Bf as [Ba Bb].
    apply branch_pointwise; intro l; [apply (IHa n)|apply (IHb n)]; auto;
      apply assume_bounded; auto; apply truthy_bounded; exact Bt.
Qed.
Definition state_boundb n s := forallb (fun x => Nat.ltb x n) (snapshot_vars (freeze s)).
Lemma state_boundb_spec n s : state_boundb n s = true <-> bounded_state n s.
Proof. unfold state_boundb,bounded_state,below; rewrite forallb_forall; setoid_rewrite Nat.ltb_lt; reflexivity. Qed.
Definition bounded_continuation n (Q : continuation) : continuation := fun s log =>
  if state_boundb n s then Q s log else (false,log).
Lemma bounded_continuation_keeps n Q : preserves_log Q -> preserves_log (bounded_continuation n Q).
Proof. intros Keep s log v H; unfold bounded_continuation; destruct (state_boundb n s); [apply Keep|]; exact H. Qed.
Lemma produce_bounded_guard f n check s log Q : bounded_state n s -> below n (production_vars f) ->
  produce_cps check s f log Q = produce_cps check s f log (bounded_continuation n Q).
Proof.
  intros Bs Bf; apply (@produce_bounded_congruence f n); auto.
  intros out l Bound; unfold bounded_continuation; apply state_boundb_spec in Bound; rewrite Bound; reflexivity.
Qed.

Theorem produce_assertion_sound pred nl rho check s w f n po pc log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (qformula_vars f) ->
  heap_meaning pred rho (h (freeze s)) (wmem w) po -> subperm po (wperm w) ->
  formula_meaning pred rho [] f (wmem w) pc -> subperm pc (wperm w) -> disjoint pc po ->
  (forall next, preserves_log (Q next)) ->
  produce_assertion check s f n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out pout local_log after_log,
    agrees_below n rho rho' /\ n <= next /\ bounded_state next out /\
    models pred nl rho' out w /\ heap_wf (freeze out) /\
    heap_meaning pred rho' (h (freeze out)) (wmem w) pout /\ joins po pc pout /\
    Q next out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Model Wf Bs Bf Old Subo Target Subc D Keep Run Valid.
  unfold produce_assertion in Run.
  destruct (prepare_production [] f n) as [[body next]|] eqn:Prepared; [|discriminate].
  assert (below n (terms_vars [])) as Be by (intros x H; contradiction).
  destruct (@prepare_production_realizes f pred nl rho [] n body next w pc Be Bf Prepared Target)
    as [rho' [Agree Meaning]].
  pose proof (@prepare_production_monotone f [] n body next Prepared) as Le.
  pose proof (@prepare_production_bounded f [] n body next Be Bf Prepared) as BoundF.
  assert (models pred nl rho' s w) as Model'.
  { apply (@snapshot_agree pred nl rho rho' (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  assert (heap_meaning pred rho' (h (freeze s)) (wmem w) po) as Old'.
  { apply (@heap_agree pred rho rho' (h (freeze s)) (bounded_agreement (bound_h Bs) Agree)); exact Old. }
  rewrite (@produce_bounded_guard body next check s log (Q next) (@below_mono n next _ Le Bs) BoundF) in Run.
  destruct (@produce_cps_sound body pred nl rho' check s w po pc log (bounded_continuation next (Q next)) final
    Sound Model' Wf Old' Subo Meaning Subc D (bounded_continuation_keeps next (Keep next)) Run Valid)
    as [out [pout [local_log [after_log [Mout [Wout [Hout [Join [K [Vl Va]]]]]]]]]].
  unfold bounded_continuation in K.
  destruct (state_boundb next out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound.
  exists rho',next,out,pout,local_log,after_log; tauto.
Qed.
