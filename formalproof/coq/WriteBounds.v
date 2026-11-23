From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  ResourceFilter Consolidate StorageConsume ConsumeStorageCPS ResourceProduction ProductionBounds WriteCPS.
Import ListNotations.
Set Implicit Arguments.
Lemma filtered_resources_bounded n hs keep : below n (flat_map resource_vars hs) ->
  below n (flat_map resource_vars (filter keep hs)).
Proof.
  intros B x H; apply in_flat_map in H as [r [Member Hx]]. apply filter_In in Member as [Member _].
  apply B,in_flat_map; eauto.
Qed.
Lemma rem_access_bounded n hs mode check ps d : below n (flat_map resource_vars hs) ->
  below n (flat_map resource_vars (fst (rem_access mode check ps d hs))).
Proof.
  intro B; unfold rem_access; destruct (select_resource (storage_match check ps d) hs);
    apply filtered_resources_bounded; exact B.
Qed.
Lemma with_heaps_bounded n s hs os : bounded_state n s ->
  below n (flat_map resource_vars hs) -> below n (flat_map resource_vars os) -> bounded_state n (with_heaps s hs os).
Proof.
  destruct s as [[b ns oldh oldo gs ps] vs]; unfold bounded_state,snapshot_vars,with_heaps; cbn.
  intros Bs Bh Bo x H; repeat rewrite in_app_iff in H.
  unfold below in Bs; repeat setoid_rewrite in_app_iff in Bs; firstorder.
Qed.
Lemma removed_storage_bounded n s check d : bounded_state n s -> bounded_state n (removed_storage s check d).
Proof.
  intro B; unfold removed_storage; apply with_heaps_bounded; [exact B|apply rem_access_bounded; apply bound_h; exact B|].
  destruct (isHybrid (freeze s)); [apply rem_access_bounded|]; apply bound_hopt; exact B.
Qed.
Lemma neq_storage_bounded n a hs : below n (term_vars a) -> below n (flat_map resource_vars hs) ->
  below n (flat_map prop_vars (neq_storage a hs)).
Proof.
  intros Ba; induction hs as [|r hs IH]; cbn; intro B; [intros x H; contradiction|].
  apply below_app in B as [Br Bh]; destruct r as [[b T [v|]]|id ts]; cbn in *;
    try (apply below_app in Br as [Bb _]); try (rewrite app_nil_r in Br);
    try (exact (IH Bh)).
  all: apply below_app; split; [apply below_app; auto|apply IH; exact Bh].
Qed.
Lemma sep_facts_bounded n hs : below n (flat_map resource_vars hs) -> below n (flat_map prop_vars (sep_facts hs)).
Proof.
  induction hs as [|r hs IH]; cbn; intro B; [intros x H; contradiction|].
  apply below_app in B as [Br Bh]; destruct r as [[a T [v|]]|id ts]; cbn in *; try (exact (IH Bh)).
  all: rewrite flat_map_app; apply below_app; split.
  all: try (apply IH; exact Bh).
  all: apply neq_storage_bounded; [apply below_app in Br; tauto|exact Bh].
Qed.
Lemma consolidate_bounded n s : bounded_state n s -> bounded_state n (consolidate s).
Proof.
  intro B; pose proof (@sep_facts_bounded n (h (freeze s)) (bound_h B)) as Facts.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,consolidate,with_pi in *; cbn in *.
  rewrite flat_map_app; intros x H; repeat rewrite in_app_iff in H.
  unfold below in B; repeat setoid_rewrite in_app_iff in B; firstorder.
Qed.
Lemma consume_storage_step_bounded pred check s d log out final n :
  bounded_state n s -> consume_storage_step pred check s d log = Some (out,final) -> bounded_state n out.
Proof.
  intros B; unfold consume_storage_step;
    destruct (isHybrid (freeze s));
    destruct (snd (rem_access true check (pi (freeze s)) d (h (freeze s))) ||
      snd (rem_access true check (pi (freeze s)) d (hopt (freeze s))));
    destruct (snd (rem_access false check (pi (freeze s)) d (h (freeze s))));
    intro E; inversion E; subst; apply removed_storage_bounded; exact B.
Qed.
Definition write_updater_scoped (upd : write_updater) := forall code before event after n,
  bounded_state n before -> bounded_state n after ->
  below n (term_vars (write_address event)) -> below n (term_vars (write_value event)) ->
  below n (flat_map (fun a => terms_vars (nl_args a)) (upd code before event after)).
Lemma update_write_bounded upd code before event after n : write_updater_scoped upd ->
  bounded_state n before -> bounded_state n after ->
  below n (term_vars (write_address event)) -> below n (term_vars (write_value event)) ->
  bounded_state n (update_write upd code before event after).
Proof.
  intros Scoped Bb Ba Baddr Bvalue; pose proof (Scoped code before event after n Bb Ba Baddr Bvalue) as BN.
  destruct after as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,update_write,with_eta in *; cbn in *.
  intros x H; repeat rewrite in_app_iff in H.
  unfold below in Ba; repeat setoid_rewrite in_app_iff in Ba; firstorder.
Qed.
Theorem write_cps_bounded_guard pred check upd code before s event log Q n :
  write_updater_scoped upd -> bounded_state n before -> bounded_state n s ->
  below n (term_vars (write_address event)) -> below n (term_vars (write_value event)) ->
  write_cps pred check upd code before s event log Q =
    write_cps pred check upd code before s event log (bounded_continuation n Q).
Proof.
  intros Scoped Bb Bs Ba Bv; unfold write_cps,consume_storage; cbn [addcheck].
  destruct (consume_storage_step pred check
    (consolidate (State (freeze s) (HVC 0 (freeze s) (cell_goal pred (Cell (write_address event) (write_type event) None))::vcs s)))
    (Cell (write_address event) (write_type event) None)
    (HVC 0 (freeze s) (cell_goal pred (Cell (write_address event) (write_type event) None))::log))
    as [[residual local_log]|] eqn:Step; [|reflexivity].
  unfold bounded_continuation.
  assert (bounded_state n (update_write upd code before event (produce_chunk residual
    (Storage (Cell (write_address event) (write_type event) (Some (write_value event))))))) as Bound.
  { apply update_write_bounded; auto. apply produce_chunk_bounded.
    - eapply consume_storage_step_bounded; [|exact Step]. apply consolidate_bounded; exact Bs.
    - cbn; apply below_app; auto. }
  apply state_boundb_spec in Bound; rewrite Bound; reflexivity.
Qed.
Lemma empty_write_updater_scoped : write_updater_scoped empty_write_updater.
Proof. intros code before event after n Bb Ba Baddr Bvalue x H; contradiction. Qed.

Theorem write_cps_sound_bounded pred nl rho check upd code before s w event n log Q final :
  symcheck_sound check -> MemoryFrame.predicates_local pred -> write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n before -> bounded_state n s ->
  below n (term_vars (write_address event)) -> below n (term_vars (write_value event)) -> preserves_log Q ->
  write_cps pred check upd code before s event log Q = (true,final) -> log_valid pred nl final ->
  exists out w' local_log,
    MemoryFrame.concrete_write w (denote rho (write_address event)) (write_type event) (denote rho (write_value event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\ bounded_state n out /\
    In (Storage (Cell (write_address event) (write_type event) (Some (write_value event)))) (h (freeze out)) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Local Update Scope Before Model Wf Bb Bs Ba Bv Keep Run Valid.
  rewrite (@write_cps_bounded_guard pred check upd code before s event log Q n Scope Bb Bs Ba Bv) in Run.
  destruct (@write_cps_sound pred nl rho check upd code before s w event log (bounded_continuation n Q) final
    Sound Local Update Before Model Wf (bounded_continuation_keeps n Keep) Run Valid)
    as [out [w' [local_log [Write [M [Wo [Member [K V]]]]]]]].
  unfold bounded_continuation in K; destruct (state_boundb n out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound; exists out,w',local_log; tauto.
Qed.
