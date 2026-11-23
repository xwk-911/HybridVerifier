From Coq Require Import List.
From HybridQCP Require Import Memory SymbolicState ReadCPS BranchCPS PredicateConsume Consolidate StorageConsume.
Import ListNotations.
Set Implicit Arguments.

Definition consume_storage pred check s d log (Q : continuation) :=
  let '(s',log') := addcheck s 0 (cell_goal pred d) log in
  match consume_storage_step pred check (consolidate s') d log' with
  | Some (out,local_log) => Q out local_log | None => (false,log') end.
Theorem consume_storage_sound pred nl rho check s w d log Q final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) -> preserves_log Q ->
  consume_storage pred check s d log Q = (true,final) -> log_valid pred nl final ->
  cell_goal pred d rho w /\ exists out local_log,
    symbolic_models pred rho (freeze out) (transfer_cell w rho d) /\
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
  split; [exact Goal|]. exists out,local_log; tauto.
Qed.
Theorem consume_storage_cps_keeps_log pred check s d log Q :
  preserves_log Q -> forall v, In v log -> In v (snd (consume_storage pred check s d log Q)).
Proof.
  intros Keep v Hin; unfold consume_storage; cbn.
  destruct (consume_storage_step pred check
    (consolidate (State (freeze s) (HVC 0 (freeze s) (cell_goal pred d)::vcs s)))
    d (HVC 0 (freeze s) (cell_goal pred d)::log)) as [[out local_log]|] eqn:E;
    cbn; [|auto].
  apply Keep. eapply consume_storage_keeps_log; [exact E|simpl; auto].
Qed.
