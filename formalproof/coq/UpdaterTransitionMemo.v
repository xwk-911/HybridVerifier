From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS MemoryFrame WriteCPS.
Import ListNotations.
Set Implicit Arguments.

(* Real semantic values, never printed hashes. Oracle soundness quantifies
   uniformly over code identifiers. Native projection must still represent
   these exact local transitions and unchanged predicate/NL meanings. *)
Record updater_transition := UpdaterTransition {
  transition_before : state;
  transition_event : write_event;
  transition_after : state
}.
Record updater_transition_memo (upd : write_updater) := UpdaterTransitionMemo {
  transition_code : nat;
  transition_input : updater_transition;
  transition_facts : list nl_atom;
  transition_computed :
    upd transition_code (transition_before transition_input)
      (transition_event transition_input) (transition_after transition_input) = transition_facts
}.

Theorem transition_memo_facts_sound pred nl upd
    (memo : updater_transition_memo upd) current rho w w' :
  current = transition_input memo -> write_updater_sound pred nl upd ->
  models pred nl rho (transition_before current) w ->
  concrete_write w (denote rho (write_address (transition_event current)))
    (write_type (transition_event current))
    (denote rho (write_value (transition_event current))) w' ->
  symbolic_models pred rho (freeze (transition_after current)) w' ->
  Forall (fun fact => nl_holds nl rho fact w') (transition_facts memo).
Proof.
  intros Match Sound Before Write After; subst current.
  rewrite <- (transition_computed memo); eapply Sound; eauto.
Qed.

Definition transition_memo_updater upd (memo : updater_transition_memo upd)
    (hit : updater_transition -> bool) : write_updater :=
  fun code before event after =>
    if hit (UpdaterTransition before event after) then transition_facts memo
    else upd code before event after.

Theorem transition_memo_hit_uses_recorded_facts upd (memo : updater_transition_memo upd) hit code before event after :
  hit (UpdaterTransition before event after) = true ->
  transition_memo_updater memo hit code before event after = transition_facts memo.
Proof. intro Hit; unfold transition_memo_updater; now rewrite Hit. Qed.

Theorem transition_memo_miss_executes_current_oracle upd (memo : updater_transition_memo upd) hit code before event after :
  hit (UpdaterTransition before event after) = false ->
  transition_memo_updater memo hit code before event after = upd code before event after.
Proof. intro Miss; unfold transition_memo_updater; now rewrite Miss. Qed.

Theorem transition_memo_updater_sound pred nl upd (memo : updater_transition_memo upd) hit :
  (forall current, hit current = true -> current = transition_input memo) ->
  write_updater_sound pred nl upd ->
  write_updater_sound pred nl (transition_memo_updater memo hit).
Proof.
  intros Match Sound code before event after rho w w' Before Write After.
  unfold transition_memo_updater.
  destruct (hit (UpdaterTransition before event after)) eqn:Hit.
  - eapply (@transition_memo_facts_sound pred nl upd memo
      (UpdaterTransition before event after)); cbn; eauto.
  - eapply Sound; eauto.
Qed.

(* NL memoization cannot restore heap resources or remove VC work. *)
Theorem transition_memo_keeps_symbolic_components upd (memo : updater_transition_memo upd) hit code before event after :
  let out := update_write (transition_memo_updater memo hit) code before event after in
  h (freeze out) = h (freeze after) /\
  hopt (freeze out) = hopt (freeze after) /\
  gamma (freeze out) = gamma (freeze after) /\
  pi (freeze out) = pi (freeze after) /\ vcs out = vcs after.
Proof. repeat split; reflexivity. Qed.

Theorem memoized_write_keeps_all_incoming_vcs pred check upd
    (memo : updater_transition_memo upd) hit code before s event log Q :
  preserves_log Q -> forall vc, In vc log ->
  In vc (snd (write_cps pred check (transition_memo_updater memo hit) code before s event log Q)).
Proof. apply write_cps_keeps_log. Qed.

Theorem memoization_does_not_validate_an_invalid_obligation pred nl log vc :
  In vc log -> ~ vc_valid pred nl vc -> ~ log_valid pred nl log.
Proof.
  intros Member Invalid Valid; apply Invalid.
  unfold log_valid in Valid; now apply Forall_forall with (x:=vc) in Valid.
Qed.

Print Assumptions transition_memo_facts_sound.
Print Assumptions transition_memo_hit_uses_recorded_facts.
Print Assumptions transition_memo_miss_executes_current_oracle.
Print Assumptions transition_memo_updater_sound.
Print Assumptions transition_memo_keeps_symbolic_components.
Print Assumptions memoized_write_keeps_all_incoming_vcs.
Print Assumptions memoization_does_not_validate_an_invalid_obligation.
