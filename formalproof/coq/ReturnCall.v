From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS
  PredicateConsume PredicatePrecision QuantifiedAssertions ResourceProduction ProduceCPS MemoryFrame
  WriteCPS CallBoundary ContractCall.
Import ListNotations.
Set Implicit Arguments.

(* This layer receives instantiated arguments and return term. It performs the
   second consume/produce of the source call rule and the one final NL update.
   Fresh result interpretation and argument evaluation are separate layers. *)
Record call_event := CallEvent {
  call_location : nat; call_function : nat; call_arguments : list term;
  call_destination : term; call_destination_type : nat; call_result : term
}.
Definition return_write e := WriteEvent (call_location e) (call_destination e)
  (call_destination_type e) (call_result e).
Definition call_updater := nat -> state -> call_event -> state -> list nl_atom.
Definition update_call (upd : call_updater) code before event after :=
  with_eta after (upd code before event after).
Definition call_updater_sound pred nl (step : valuation -> call_event -> world -> world -> Prop) (upd : call_updater) :=
  forall code before event after rho w middle w',
    models pred nl rho before w -> step rho event w middle ->
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event)
      (denote rho (call_result event)) w' ->
    symbolic_models pred rho (freeze after) w' ->
    Forall (fun n => nl_holds nl rho n w') (upd code before event after).

Definition call_return_cps pred cert check upd code before s event pre plan post log Q :=
  contract_call pred cert check s pre plan post log
    (fun returned local_log =>
      write_cps pred check empty_write_updater code returned returned (return_write event) local_log
        (fun written write_log => Q (update_call upd code before event written) write_log)).
Lemma call_return_keeps_log pred cert check upd code before s event pre plan post log Q :
  preserves_log Q -> forall v, In v log ->
  In v (snd (call_return_cps pred cert check upd code before s event pre plan post log Q)).
Proof.
  intro Keep; apply contract_call_keeps_log.
  intros returned local_log; apply write_cps_keeps_log.
  intros written write_log v Hin; apply Keep; exact Hin.
Qed.

Theorem call_return_sound pred nl rho cert check upd code before s event w middle pre plan post step log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  external_contract pred nl (step rho event) pre post -> call_updater_sound pred nl step upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  call_return_cps pred cert check upd code before s event pre plan post log Q = (true,final) ->
  log_valid pred nl final -> step rho event w middle ->
  exists out w' local_log after_log,
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event)
      (denote rho (call_result event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\
    In (Storage (Cell (call_destination event) (call_destination_type event) (Some (call_result event)))) (h (freeze out)) /\
    Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Update Before Model Wf Keep Run Valid Step.
  set (K := fun written write_log => Q (update_call upd code before event written) write_log).
  assert (preserves_log K) as KeepK by (intros st lt v H; apply Keep; exact H).
  assert (preserves_log (fun returned local_log =>
    write_cps pred check empty_write_updater code returned returned (return_write event) local_log K)) as KeepWrite.
  { intros returned local_log; apply write_cps_keeps_log; exact KeepK. }
  destruct (@contract_call_sound pred nl rho cert check s w middle pre plan post (step rho event) log
    (fun returned local_log => write_cps pred check empty_write_updater code returned returned
      (return_write event) local_log K) final Sound Policy Local Contract Model Wf KeepWrite Run Valid Step)
    as [returned [local_log [after_log [Mret [Wret [WriteRun [Vl Va]]]]]]].
  destruct (@write_cps_sound pred nl rho check empty_write_updater code returned returned middle (return_write event)
    local_log K after_log Sound Local (@empty_write_updater_sound pred nl) Mret Mret Wret KeepK WriteRun Va)
    as [written [w' [write_log [Writes [Mw [Ww [Cell [End Vw]]]]]]]].
  assert (symbolic_models pred rho (freeze written) w') as Symbolic by (destruct Mw as [H [O [G [P N]]]]; unfold symbolic_models; tauto).
  assert (models pred nl rho (update_call upd code before event written) w') as Updated.
  { apply reattach_updated_nl; [exact Symbolic|]. eapply Update; eauto. }
  exists (update_call upd code before event written),w',write_log,after_log.
  split; [exact Writes|]. split; [exact Updated|]. split; [exact Ww|].
  split; [exact Cell|]. split; [exact End|auto].
Qed.
Definition empty_call_updater : call_updater := fun _ _ _ _ => [].
Lemma empty_call_updater_sound pred nl step : call_updater_sound pred nl step empty_call_updater.
Proof. intros code before event after rho w middle w' Before Step Writes After; constructor. Qed.

Theorem call_return_at_result_sound pred nl rho cert check upd code before s event w middle pre plan post step log Q final :
  symcheck_sound check -> policy_sound pred cert -> predicates_local pred ->
  external_result pred nl rho pre post w middle -> call_updater_sound pred nl step upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  call_return_cps pred cert check upd code before s event pre plan post log Q = (true,final) ->
  log_valid pred nl final -> step rho event w middle ->
  exists out w' local_log after_log,
    concrete_write middle (denote rho (call_destination event)) (call_destination_type event)
      (denote rho (call_result event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\
    In (Storage (Cell (call_destination event) (call_destination_type event) (Some (call_result event)))) (h (freeze out)) /\
    Q out local_log = (true,after_log) /\ log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Local Contract Update Before Model Wf Keep Run Valid Step.
  set (K := fun written write_log => Q (update_call upd code before event written) write_log).
  assert (preserves_log K) as KeepK by (intros st lt v H; apply Keep; exact H).
  assert (preserves_log (fun returned local_log =>
    write_cps pred check empty_write_updater code returned returned (return_write event) local_log K)) as KeepWrite.
  { intros returned local_log; apply write_cps_keeps_log; exact KeepK. }
  destruct (@contract_call_at_result_sound pred nl rho cert check s w middle pre plan post log
    (fun returned local_log => write_cps pred check empty_write_updater code returned returned
      (return_write event) local_log K) final Sound Policy Local Contract Model Wf KeepWrite Run Valid)
    as [returned [local_log [after_log [Mret [Wret [WriteRun [Vl Va]]]]]]].
  destruct (@write_cps_sound pred nl rho check empty_write_updater code returned returned middle (return_write event)
    local_log K after_log Sound Local (@empty_write_updater_sound pred nl) Mret Mret Wret KeepK WriteRun Va)
    as [written [w' [write_log [Writes [Mw [Ww [Cell [End Vw]]]]]]]].
  assert (symbolic_models pred rho (freeze written) w') as Symbolic by (destruct Mw as [H [O [G [P N]]]]; unfold symbolic_models; tauto).
  assert (models pred nl rho (update_call upd code before event written) w') as Updated.
  { apply reattach_updated_nl; [exact Symbolic|]. eapply Update; eauto. }
  exists (update_call upd code before event written),w',write_log,after_log.
  split; [exact Writes|]. split; [exact Updated|]. split; [exact Ww|].
  split; [exact Cell|]. split; [exact End|auto].
Qed.
