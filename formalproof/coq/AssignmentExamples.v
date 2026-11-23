From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume MemoryFrame WriteCPS WriteBounds AssignmentCPS SourceExamples.
Import ListNotations.
Definition assign_entry := State (Snapshot true [NLAtom 0 [Sym 0]] []
  [Storage (Cell (Sym 0) 0 (Some (Lit 7))) ] [(3,Sym 0)] []) [].
Definition assign_rhs := CAtom (EValue (Lit 9)).
Definition assign_vc := HVC 0 (freeze assign_entry) (cell_goal no_pred (Cell (Sym 0) 0 None)).
Definition assign_log := [assign_vc;assign_vc].
Definition assign_exit := State (Snapshot true [] [Storage (Cell (Sym 0) 0 (Some (Lit 9)))] [] [(3,Sym 0)] []) assign_log.
Lemma assign_entry_models : models no_pred read_nl rho_entry assign_entry w_entry.
Proof.
  pose proof entry_models as [H [_ [G [P N]]]]. split; [exact H|]. split; [|tauto].
  constructor; [|constructor]. exists (fun a => a=1); split; [intros a Ha; exact Ha|].
  split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Lemma assign_vc_valid : vc_valid no_pred read_nl assign_vc.
Proof.
  intros rho w M.
  pose proof (@snapshot_resource_holds no_pred read_nl rho (freeze assign_entry) w
    (Storage (Cell (Sym 0) 0 (Some (Lit 7)))) M ltac:(right; left; reflexivity)) as R.
  destruct R as [p [Sub Cell]]. exists p; split; [exact Sub|]. exact (@initialized_implies_permission (rho 0) 0 7 (wmem w) p Cell).
Qed.
Lemma assign_log_valid : log_valid no_pred read_nl assign_log.
Proof. repeat constructor; exact assign_vc_valid. Qed.
Example assignment_actual_post_state (Q : nat -> continuation) :
  exec_assignment no_pred no_solver empty_write_updater 0 10 assign_entry (LocalLvalue 3) assign_rhs 0 1 [] Q =
  Q 1 assign_exit assign_log.
Proof. reflexivity. Qed.
Example dereference_assignment_actual_post_state (Q : nat -> continuation) :
  exec_assignment no_pred no_solver empty_write_updater 0 10 assign_entry
    (DerefLvalue (CAtom (EValue (Sym 0)))) assign_rhs 0 1 [] Q = Q 1 assign_exit assign_log.
Proof. reflexivity. Qed.
Example old_optimistic_value_is_removed : hopt (freeze assign_exit) = [] /\
  h (freeze assign_exit) = [Storage (Cell (Sym 0) 0 (Some (Lit 9)))] /\
  eta (freeze assign_exit) = [] /\ isHybrid (freeze assign_exit) = true.
Proof. repeat split; reflexivity. Qed.
Lemma no_pred_local : predicates_local no_pred.
Proof. intros id args; apply emp_local. Qed.
Theorem full_assignment_sound : exists rho' next out w' local_log local_final,
  agrees_below 1 rho_entry rho' /\ 1<=next /\ assignment_executes rho_entry w_entry (LocalLvalue 3) assign_rhs 0 w' /\
  models no_pred read_nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
  pass_arm out local_log = (true,local_final) /\ log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl local_final.
Proof.
  eapply (@exec_assignment_sound no_pred read_nl rho_entry no_solver empty_write_updater 0 10 assign_entry w_entry
    (LocalLvalue 3) assign_rhs 0 1 [] (fun _ => pass_arm) assign_log).
  - exact no_solver_sound.
  - exact no_pred_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - exact assign_entry_models.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; cbn in H; destruct H as [<-|[<-|[<-|[]]]]; lia.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact assign_log_valid.
Qed.

Definition null_write_vc := HVC 0 (freeze assign_entry) (cell_goal no_pred (Cell (Lit 0) 0 None)).
Definition null_write_log := [null_write_vc;null_write_vc].
Example null_write_symbolically_continues :
  exec_assignment no_pred no_solver empty_write_updater 0 11 assign_entry
    (DerefLvalue (CAtom (EValue (Lit 0)))) assign_rhs 0 1 [] (fun _ => pass_arm) = (true,null_write_log).
Proof. reflexivity. Qed.
Theorem null_write_is_rejected : ~log_valid no_pred read_nl null_write_log.
Proof.
  intro Valid; inversion Valid as [|v vs V Rest]; subst.
  destruct (V rho_entry w_entry assign_entry_models) as [p [Sub [Nonzero _]]].
  apply Nonzero; reflexivity.
Qed.

(* A purported SL predicate that observes a cell it does not own is nonlocal.
   Treating arbitrary memory-dependent Coq functions as SL predicates would
   invalidate the frame argument, so the source interface excludes them. *)
Definition illicit_observer : SL := fun m p => emp m p /\ m 1 = Some (0,Some 7).
Theorem illicit_observer_not_local : ~assertion_local illicit_observer.
Proof.
  intro Local.
  assert (illicit_observer (wmem w_entry) (fun _ => False)) as Old.
  { split; [intros a H; contradiction|reflexivity]. }
  pose proof (Local (wmem w_entry) (write (wmem w_entry) 1 0 9) (fun _ => False)
    ltac:(intros a H; contradiction) Old) as [_ Bad].
  discriminate.
Qed.

Definition conditional_rhs := CIf (CAtom (EValue (Lit 1))) assign_rhs (CAtom (EValue (Lit 8))).
Definition guarded_assign_vc P := HVC 0 (freeze (assume assign_entry P)) (cell_goal no_pred (Cell (Sym 0) 0 None)).
Definition positive_assign_vc := guarded_assign_vc (truthy (Lit 1)).
Definition negative_assign_vc := guarded_assign_vc (sprop_not (truthy (Lit 1))).
Definition conditional_assign_log := [negative_assign_vc;negative_assign_vc;positive_assign_vc;positive_assign_vc].
Lemma guarded_assign_vc_valid P : vc_valid no_pred read_nl (guarded_assign_vc P).
Proof.
  intros rho w M; apply assign_vc_valid.
  apply assume_models in M; exact (proj1 M).
Qed.
Example conditional_assignment_explores_both_logs :
  exec_assignment no_pred no_solver empty_write_updater 0 12 assign_entry (LocalLvalue 3)
    conditional_rhs 0 1 [] (fun _ => pass_arm) = (true,conditional_assign_log).
Proof. reflexivity. Qed.
Lemma conditional_assignment_log_valid : log_valid no_pred read_nl conditional_assign_log.
Proof. repeat constructor; apply guarded_assign_vc_valid. Qed.
Theorem conditional_assignment_sound : exists rho' next out w' local_log local_final,
  agrees_below 1 rho_entry rho' /\ 1<=next /\ assignment_executes rho_entry w_entry (LocalLvalue 3) conditional_rhs 0 w' /\
  models no_pred read_nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
  pass_arm out local_log = (true,local_final) /\ log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl local_final.
Proof.
  eapply (@exec_assignment_sound no_pred read_nl rho_entry no_solver empty_write_updater 0 12 assign_entry w_entry
    (LocalLvalue 3) conditional_rhs 0 1 [] (fun _ => pass_arm) conditional_assign_log).
  - exact no_solver_sound.
  - exact no_pred_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - exact assign_entry_models.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; cbn in H; destruct H as [<-|[<-|[<-|[]]]]; lia.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact conditional_assignment_explores_both_logs.
  - exact conditional_assignment_log_valid.
Qed.
