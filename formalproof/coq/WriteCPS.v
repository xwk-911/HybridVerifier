From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume
  Consolidate StorageConsume ConsumeStorageCPS ResourceProduction MemoryFrame.
Import ListNotations.
Set Implicit Arguments.

(* An assignment event after evaluating its lvalue and right-hand side. The
   source-code/location identifiers remain arguments to the updater. *)
Record write_event := WriteEvent { write_location : nat; write_address : term;
  write_type : nat; write_value : term }.
Definition write_updater := nat -> state -> write_event -> state -> list nl_atom.
Definition update_write (upd : write_updater) code before event after :=
  with_eta after (upd code before event after).
Definition write_updater_sound pred nl (upd : write_updater) :=
  forall code before event after rho w w',
    models pred nl rho before w ->
    concrete_write w (denote rho (write_address event)) (write_type event)
      (denote rho (write_value event)) w' ->
    symbolic_models pred rho (freeze after) w' ->
    Forall (fun n => nl_holds nl rho n w') (upd code before event after).

Definition write_cps pred check upd code before s event log (Q : continuation) :=
  consume_storage pred check s (Cell (write_address event) (write_type event) None) log
    (fun residual local_log =>
      let produced := produce_chunk residual
        (Storage (Cell (write_address event) (write_type event) (Some (write_value event)))) in
      Q (update_write upd code before event produced) local_log).
Theorem write_cps_keeps_log pred check upd code before s event log Q :
  preserves_log Q -> forall v, In v log -> In v (snd (write_cps pred check upd code before s event log Q)).
Proof. intros Keep; apply consume_storage_cps_keeps_log; intros out l v H; apply Keep; exact H. Qed.

Lemma consume_storage_sound_wf pred nl rho check s w d log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  consume_storage pred check s d log Q = (true,final) -> log_valid pred nl final ->
  cell_goal pred d rho w /\ exists out local_log,
    symbolic_models pred rho (freeze out) (transfer_cell w rho d) /\ heap_wf (freeze out) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Model Wf Keep Run Valid.
  unfold consume_storage in Run; cbn in Run.
  set (s0 := consolidate (fst (addcheck s 0 (cell_goal pred d) log))) in *.
  set (log0 := snd (addcheck s 0 (cell_goal pred d) log)) in *.
  change (match consume_storage_step pred check s0 d log0 with
    Some (out,local_log) => Q out local_log | None => (false,log0) end = (true,final)) in Run.
  destruct (consume_storage_step pred check s0 d log0) as [[out local_log]|] eqn:Step; [|discriminate].
  assert (log_valid pred nl local_log) as LocalValid.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    specialize (Keep out local_log v H); rewrite Run in Keep; exact Keep. }
  assert (models pred nl rho s0 w) as M0 by (apply consolidate_sound; exact Model).
  assert (heap_wf (freeze s0)) as W0 by (apply consolidate_heap_wf; exact Wf).
  destruct (@consume_storage_step_sound pred nl rho s0 w check d log0 out local_log
    Sound M0 W0 Step LocalValid) as [Goal Frame].
  pose proof (@consume_storage_heap_wf pred check s0 d log0 out local_log W0 Step) as Wout.
  split; [exact Goal|]. exists out,local_log; tauto.
Qed.

Theorem write_cps_sound pred nl rho check upd code before s w event log Q final :
  symcheck_sound check -> predicates_local pred -> write_updater_sound pred nl upd ->
  models pred nl rho before w -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  write_cps pred check upd code before s event log Q = (true,final) -> log_valid pred nl final ->
  exists out w' local_log,
    concrete_write w (denote rho (write_address event)) (write_type event) (denote rho (write_value event)) w' /\
    models pred nl rho out w' /\ heap_wf (freeze out) /\
    In (Storage (Cell (write_address event) (write_type event) (Some (write_value event)))) (h (freeze out)) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Local Update Before Model Wf Keep Run Valid.
  unfold write_cps in Run.
  assert (preserves_log (fun residual local_log =>
    Q (update_write upd code before event (produce_chunk residual
      (Storage (Cell (write_address event) (write_type event) (Some (write_value event)))))) local_log)) as K.
  { intros residual l v H; apply Keep; exact H. }
  destruct (@consume_storage_sound_wf pred nl rho check s w
    (Cell (write_address event) (write_type event) None) log _ final Sound Model Wf K Run Valid)
    as [Goal [residual [local_log [Frame [Wr [End Vl]]]]]].
  pose proof (@storage_holds_cell pred rho w _ Goal) as Cell.
  destruct Cell as [Own [Nonzero [old Value]]].
  set (w' := written_world w (denote rho (write_address event)) (write_type event) (denote rho (write_value event))).
  assert (concrete_write w (denote rho (write_address event)) (write_type event) (denote rho (write_value event)) w') as Writes.
  { econstructor; eauto. }
  set (produced := produce_chunk residual
    (Storage (Cell (write_address event) (write_type event) (Some (write_value event))))).
  assert (symbolic_models pred rho (freeze produced) w') as Produced.
  { eapply produce_written_cell; eauto. }
  assert (models pred nl rho (update_write upd code before event produced) w') as Updated.
  { apply reattach_updated_nl; [exact Produced|]. eapply Update; eauto. }
  exists (update_write upd code before event produced),w',local_log.
  split; [exact Writes|]. split; [exact Updated|]. split; [exact Wr|].
  split; [left; reflexivity|]. split; assumption.
Qed.

Definition empty_write_updater : write_updater := fun _ _ _ _ => [].
Lemma empty_write_updater_sound pred nl : write_updater_sound pred nl empty_write_updater.
Proof. intros code before event after rho w w' Model Write Symbolic; constructor. Qed.
