From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision StorageConsume ConsumeStorageCPS ResourceProduction QuantifiedAssertions QuantifiedSupport
  QuantifiedControl ProductionBinders ProductionBounds WriteCPS WriteBounds ConsumeBounds
  ProduceCPS CallBoundary ContractCall ReturnCall FreshCall.
Import ListNotations.
Set Implicit Arguments.

Lemma empty_eta_bounded n s : bounded_state n s -> bounded_state n (with_eta s []).
Proof.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,with_eta; cbn.
  intros B x H; apply B; unfold snapshot_vars; cbn; repeat rewrite in_app_iff in *; cbn in H; tauto.
Qed.
Definition call_updater_scoped (upd : call_updater) := forall code before event after n,
  bounded_state n before -> bounded_state n after ->
  below n (terms_vars (call_arguments event)) -> below n (term_vars (call_destination event)) ->
  below n (term_vars (call_result event)) ->
  below n (flat_map (fun a => terms_vars (nl_args a)) (upd code before event after)).
Lemma update_call_bounded n upd code before event after : call_updater_scoped upd ->
  bounded_state n before -> bounded_state n after ->
  below n (terms_vars (call_arguments event)) -> below n (term_vars (call_destination event)) ->
  below n (term_vars (call_result event)) -> bounded_state n (update_call upd code before event after).
Proof.
  intros Scope Bb Ba Bargs Bd Br; pose proof (Scope code before event after n Bb Ba Bargs Bd Br) as BN.
  destruct after as [[b ns hs os gs ps] vs]; unfold bounded_state,snapshot_vars,update_call,with_eta in *; cbn in *.
  intros x H; repeat rewrite in_app_iff in H.
  unfold below in Ba; repeat setoid_rewrite in_app_iff in Ba; firstorder.
Qed.
Lemma empty_call_updater_scoped : call_updater_scoped empty_call_updater.
Proof. intros code before event after n Bb Ba Bargs Bd Br x H; contradiction. Qed.

Lemma write_cps_bounded_congruence pred check upd code before s event log Q Q' n :
  write_updater_scoped upd -> bounded_state n before -> bounded_state n s ->
  below n (term_vars (write_address event)) -> below n (term_vars (write_value event)) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  write_cps pred check upd code before s event log Q = write_cps pred check upd code before s event log Q'.
Proof.
  intros Scope Bb Bs Ba Bv Equal; unfold write_cps,consume_storage; cbn [addcheck].
  destruct (consume_storage_step pred check
    (Consolidate.consolidate (State (freeze s) (HVC 0 (freeze s) (cell_goal pred (Cell (write_address event) (write_type event) None))::vcs s)))
    (Cell (write_address event) (write_type event) None)
    (HVC 0 (freeze s) (cell_goal pred (Cell (write_address event) (write_type event) None))::log))
    as [[residual local_log]|] eqn:Step; [|reflexivity].
  apply Equal,update_write_bounded; auto.
  apply produce_chunk_bounded.
  - eapply consume_storage_step_bounded; [|exact Step]; apply consolidate_bounded; exact Bs.
  - cbn; apply below_app; auto.
Qed.
Theorem contract_call_bounded_congruence pred cert check s pre plan post log Q Q' n :
  bounded_state n s -> below n (qformula_vars pre) -> below n (plan_vars plan) -> below n (production_vars post) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  contract_call pred cert check s pre plan post log Q = contract_call pred cert check s pre plan post log Q'.
Proof.
  intros Bs Bpre Bplan Bpost Equal; unfold contract_call.
  apply (@consume_assertion_bounded_congruence pred cert check s pre plan log _ _ n); auto.
  intros residual l B; unfold produce_call_post.
  apply (@produce_bounded_congruence post n); auto; apply empty_eta_bounded; exact B.
Qed.
Theorem call_return_bounded_congruence pred cert check upd code before s event pre plan post log Q Q' n :
  call_updater_scoped upd -> bounded_state n before -> bounded_state n s ->
  below n (qformula_vars pre) -> below n (plan_vars plan) -> below n (production_vars post) ->
  below n (terms_vars (call_arguments event)) -> below n (term_vars (call_destination event)) ->
  below n (term_vars (call_result event)) ->
  (forall out l, bounded_state n out -> Q out l = Q' out l) ->
  call_return_cps pred cert check upd code before s event pre plan post log Q =
  call_return_cps pred cert check upd code before s event pre plan post log Q'.
Proof.
  intros Scope Bb Bs Bpre Bplan Bpost Bargs Bd Br Equal; unfold call_return_cps.
  apply (@contract_call_bounded_congruence pred cert check s pre plan post log _ _ n); auto.
  intros returned l B; apply (@write_cps_bounded_congruence pred check empty_write_updater code returned returned (return_write event) l _ _ n); auto using empty_write_updater_scoped.
  intros written ll Bw; apply Equal,update_call_bounded; assumption.
Qed.
Theorem fresh_call_bounded_guard pred cert check upd code before s loc fn args destination T n pre plan post log Q :
  call_updater_scoped upd -> bounded_state n before -> bounded_state n s ->
  below n (qformula_vars pre) -> below (S n) (plan_vars plan) -> below (S n) (production_vars post) ->
  below n (terms_vars args) -> below n (term_vars destination) ->
  fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q =
  fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log
    (fun next => bounded_continuation next (Q next)).
Proof.
  intros Scope Bb Bs Bpre Bplan Bpost Bargs Bd; unfold fresh_call_cps.
  apply (@call_return_bounded_congruence pred cert check upd code before s (fresh_call_event loc fn args destination T n) pre plan post log _ _ (S n)); auto; cbn [fresh_call_event call_arguments call_destination call_result].
  - apply (@below_mono n (S n)); [lia|exact Bb].
  - apply (@below_mono n (S n)); [lia|exact Bs].
  - apply (@below_mono n (S n)); [lia|exact Bpre].
  - apply (@below_mono n (S n)); [lia|exact Bargs].
  - apply (@below_mono n (S n)); [lia|exact Bd].
  - intros x H; cbn in H; destruct H as [<-|[]]; lia.
  - intros out l B; unfold bounded_continuation; apply state_boundb_spec in B; rewrite B; reflexivity.
Qed.
Theorem fresh_call_sound_bounded pred nl rho cert check upd code before s loc fn args destination T n
    pre plan post step w v middle log Q final :
  symcheck_sound check -> policy_sound pred cert -> MemoryFrame.predicates_local pred ->
  returning_contract pred nl step pre post n -> call_updater_sound pred nl (returned_step step) upd ->
  call_updater_scoped upd -> models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n before -> bounded_state n s -> below n (qformula_vars pre) ->
  below (S n) (plan_vars plan) -> below (S n) (production_vars post) -> below n (terms_vars args) ->
  below n (term_vars destination) -> (forall next, preserves_log (Q next)) ->
  fresh_call_cps pred cert check upd code before s loc fn args destination T n pre plan post log Q = (true,final) ->
  log_valid pred nl final -> step w v middle ->
  exists out w' local_log after_log,
    agrees_below n rho (assign_symbol rho n v) /\
    MemoryFrame.concrete_write middle (denote rho destination) T v w' /\
    models pred nl (assign_symbol rho n v) out w' /\ heap_wf (freeze out) /\ bounded_state (S n) out /\
    In (Storage (Cell destination T (Some (Sym n)))) (h (freeze out)) /\
    Q (S n) out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Update Scope Before Model Wf Bb Bs Bpre Bplan Bpost Bargs Bd Keep Run Valid Step.
  rewrite (@fresh_call_bounded_guard pred cert check upd code before s loc fn args destination T n pre plan post log Q
    Scope Bb Bs Bpre Bplan Bpost Bargs Bd) in Run.
  destruct (@fresh_call_sound pred nl rho cert check upd code before s loc fn args destination T n pre plan post step w v middle
    log (fun next => bounded_continuation next (Q next)) final Sound Policy Local Contract Update Before Model Wf
    Bb Bs Bpre Bd ltac:(intro next; apply bounded_continuation_keeps,Keep) Run Valid Step)
    as [out [w' [local_log [after_log [Agree [Write [M [Wo [Cell [K [Vl Va]]]]]]]]]]].
  unfold bounded_continuation in K; destruct (state_boundb (S n) out) eqn:Bound; [|discriminate].
  apply state_boundb_spec in Bound; exists out,w',local_log,after_log; tauto.
Qed.
