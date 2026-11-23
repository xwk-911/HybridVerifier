From Coq Require Import List Arith Bool.
From HybridQCP Require Import SymbolicState.
Import ListNotations.
Set Implicit Arguments.

(* An arrival is one native transfer's whole list of path states. The scope
   transformer is the existing native/source interface, not a permission grant.
   Pointer/source-position decoding and early-stop CFG simulation remain separate. *)
Record transfer_arrival := TransferArrival {
  incoming_paths : list state;
  exited_paths : list state
}.
Inductive transfer_phase := BeforeTransfer | AfterTransfer.
Record transfer_event := TransferEvent {
  event_operation : nat;
  event_phase : transfer_phase;
  event_paths : list state
}.
Definition record_transfer (bound : option nat) (arrival : transfer_arrival) :=
  match bound with
  | None => []
  | Some operation =>
      [TransferEvent operation BeforeTransfer (incoming_paths arrival);
       TransferEvent operation AfterTransfer (exited_paths arrival)]
  end.
Definition phase_eqb p q :=
  match p, q with
  | BeforeTransfer, BeforeTransfer | AfterTransfer, AfterTransfer => true
  | _, _ => false
  end.
Definition selected_paths operation phase events :=
  flat_map (fun event =>
    if Nat.eqb (event_operation event) operation && phase_eqb (event_phase event) phase
    then event_paths event else []) events.
Definition record_arrivals bound arrivals := flat_map (record_transfer bound) arrivals.

Lemma before_transfer_is_incoming operation arrival :
  selected_paths operation BeforeTransfer (record_transfer (Some operation) arrival) =
  incoming_paths arrival.
Proof.
  unfold selected_paths, record_transfer; cbn.
  now rewrite Nat.eqb_refl, app_nil_r.
Qed.

Lemma after_transfer_is_exited_incoming operation arrival :
  selected_paths operation AfterTransfer (record_transfer (Some operation) arrival) =
  exited_paths arrival.
Proof.
  unfold selected_paths, record_transfer; cbn.
  now rewrite Nat.eqb_refl, app_nil_r.
Qed.

Lemma foreign_operation_has_no_arrival bound requested phase arrival :
  bound <> requested ->
  selected_paths requested phase (record_transfer (Some bound) arrival) = [].
Proof.
  intro Different; apply Nat.eqb_neq in Different.
  unfold selected_paths, record_transfer; cbn; rewrite Different; reflexivity.
Qed.

Lemma selected_paths_append operation phase first second :
  selected_paths operation phase (first ++ second) =
  selected_paths operation phase first ++ selected_paths operation phase second.
Proof. unfold selected_paths; apply flat_map_app. Qed.

Theorem all_before_arrivals_exact operation arrivals :
  selected_paths operation BeforeTransfer (record_arrivals (Some operation) arrivals) =
  flat_map incoming_paths arrivals.
Proof.
  induction arrivals as [|arrival tail IH]; [reflexivity|].
  unfold record_arrivals in IH.
  cbn [record_arrivals flat_map]; rewrite selected_paths_append.
  now rewrite before_transfer_is_incoming, IH.
Qed.

Theorem all_after_arrivals_exact operation arrivals :
  selected_paths operation AfterTransfer (record_arrivals (Some operation) arrivals) =
  flat_map exited_paths arrivals.
Proof.
  induction arrivals as [|arrival tail IH]; [reflexivity|].
  unfold record_arrivals in IH.
  cbn [record_arrivals flat_map]; rewrite selected_paths_append.
  now rewrite after_transfer_is_exited_incoming, IH.
Qed.

Theorem every_before_path_retained operation arrivals path :
  In path (flat_map incoming_paths arrivals) ->
  In path (selected_paths operation BeforeTransfer
    (record_arrivals (Some operation) arrivals)).
Proof. now rewrite all_before_arrivals_exact. Qed.

Theorem every_after_path_retained operation arrivals path :
  In path (flat_map exited_paths arrivals) ->
  In path (selected_paths operation AfterTransfer
    (record_arrivals (Some operation) arrivals)).
Proof. now rewrite all_after_arrivals_exact. Qed.

Theorem missing_binding_has_no_observation requested phase arrivals :
  selected_paths requested phase (record_arrivals None arrivals) = [].
Proof.
  induction arrivals as [|arrival tail IH]; [reflexivity|].
  cbn [record_arrivals record_transfer flat_map] in *; exact IH.
Qed.

(* Logging binds observations only. The transfer's existing symbolic result and
   complete VC log are retained exactly, irrespective of the recorded binding. *)
Definition instrumented_transfer bound arrival (native_result : state * list hybrid_vc) :=
  (native_result, record_transfer bound arrival).
Theorem instrumentation_preserves_state_and_debts bound arrival native_result :
  fst (instrumented_transfer bound arrival native_result) = native_result.
Proof. reflexivity. Qed.

Print Assumptions before_transfer_is_incoming.
Print Assumptions after_transfer_is_exited_incoming.
Print Assumptions foreign_operation_has_no_arrival.
Print Assumptions selected_paths_append.
Print Assumptions all_before_arrivals_exact.
Print Assumptions all_after_arrivals_exact.
Print Assumptions every_before_path_retained.
Print Assumptions every_after_path_retained.
Print Assumptions missing_binding_has_no_observation.
Print Assumptions instrumentation_preserves_state_and_debts.
