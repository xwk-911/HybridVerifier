From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval PredicateConsume
  StorageConsume ConsumeStorageCPS ResourceProduction ProduceCPS MemoryFrame CallBoundary SourceExamples.
Import ListNotations.
Definition old_value_nl : nl_interpretation := fun _ _ w => wmem w 1 = Some (0,Some 7).
Definition one_permission : permission := fun a => a=1.
Definition call_before_world := World (fun a => if Nat.eq_dec a 1 then Some (0,Some 7) else None)
  one_permission (fun _ => None).
Definition call_after_world := written_world call_before_world 1 0 9.
Definition old_nl_atom := NLAtom 0 [].
Definition old_call_state := State (Snapshot true [old_nl_atom]
  [Storage (Cell (Lit 1) 0 (Some (Lit 7)))] [] [] []) [].
Definition stale_residual := State (Snapshot true [old_nl_atom] [] [] [] []) [].
Definition returned_cell := Storage (Cell (Lit 1) 0 (Some (Lit 9))).
Definition post_prefix := produce_chunk stale_residual returned_cell.
Definition post_body := ProdSep (ProdResource returned_cell)
  (ProdIf (Lit 1) ProdEmp (ProdPure sprop_true)).
(* The producer's generic continuation can fail on the concretely true arm.
   A false guard adds one path fact; its additional pure assertion adds another.
   Both outcomes preserve every log entry. *)
Definition selective_cont : continuation := fun s log => (Nat.eqb (length (pi (freeze s))) 2,log).
Lemma selective_cont_keeps : preserves_log selective_cont.
Proof. intros s log v H; exact H. Qed.
Definition stale_guard_vc := HVC 0 (freeze post_prefix) (fun rho _ => ~prop_meaning (truthy (Lit 1)) rho).
Definition repaired_guard_vc := HVC 0 (freeze (produce_chunk (call_post_boundary stale_residual) returned_cell))
  (fun rho _ => ~prop_meaning (truthy (Lit 1)) rho).
Example stale_post_accepts_failed_actual_arm :
  produce_cps no_solver stale_residual post_body [] selective_cont = (true,[stale_guard_vc]).
Proof. reflexivity. Qed.
Example repaired_post_records_nonvacuous_guard :
  produce_call_post no_solver stale_residual post_body [] selective_cont = (true,[repaired_guard_vc]).
Proof. reflexivity. Qed.
Lemma stale_post_prefix_has_no_model rho w : ~models no_pred old_value_nl rho post_prefix w.
Proof.
  intro Model.
  pose proof (@snapshot_resource_holds no_pred old_value_nl rho (freeze post_prefix) w returned_cell Model
    ltac:(left; left; reflexivity)) as R.
  pose proof (@storage_holds_cell no_pred rho w (Cell (Lit 1) 0 (Some (Lit 9))) R) as [_ [_ New]].
  destruct Model as [_ [_ [_ [_ NL]]]]. inversion NL as [|a ns Old Rest]; subst.
  cbn in Old,New; congruence.
Qed.
Lemma stale_guard_vc_valid : vc_valid no_pred old_value_nl stale_guard_vc.
Proof. intros rho w Model; exfalso; exact (@stale_post_prefix_has_no_model rho w Model). Qed.
Lemma new_cell_holds : resource_meaning no_pred (fun _ => 0) returned_cell (wmem call_after_world) one_permission.
Proof. split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. Qed.
Lemma cleared_post_prefix_models : models no_pred old_value_nl (fun _ => 0)
  (produce_chunk (call_post_boundary stale_residual) returned_cell) call_after_world.
Proof.
  split.
  - exists one_permission; split; [intros a H; exact H|].
    exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split; [exact new_cell_holds|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem repaired_guard_vc_invalid : ~vc_valid no_pred old_value_nl repaired_guard_vc.
Proof.
  intro Valid; pose proof (Valid (fun _ => 0) call_after_world cleared_post_prefix_models) as FalseGuard.
  apply FalseGuard; discriminate.
Qed.
Theorem clearing_stale_nl_closes_vacuity :
  log_valid no_pred old_value_nl [stale_guard_vc] /\ ~log_valid no_pred old_value_nl [repaired_guard_vc].
Proof.
  split; [constructor; [exact stale_guard_vc_valid|constructor]|].
  intro Valid; inversion Valid; subst; apply repaired_guard_vc_invalid; assumption.
Qed.
Lemma actual_post_arm_fails : selective_cont (assume post_prefix (truthy (Lit 1))) [] = (false,[]).
Proof. reflexivity. Qed.

Definition call_pre_vc := HVC 0 (freeze old_call_state) (cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition old_call_pipeline := consume_storage no_pred no_solver old_call_state (Cell (Lit 1) 0 None) []
  (fun residual log => produce_cps no_solver residual post_body log selective_cont).
Example stale_consume_produce_pipeline : old_call_pipeline = (true,[stale_guard_vc;call_pre_vc;call_pre_vc]).
Proof. reflexivity. Qed.
Lemma old_call_state_models : models no_pred old_value_nl (fun _ => 0) old_call_state call_before_world.
Proof.
  split.
  - exists one_permission; split; [intros a H; exact H|].
    exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor|]. split; [constructor|]. split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Lemma call_pre_vc_valid : vc_valid no_pred old_value_nl call_pre_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred old_value_nl rho (freeze old_call_state) w
    (Storage (Cell (Lit 1) 0 (Some (Lit 7)))) Model ltac:(left; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 7 (wmem w) p H).
Qed.
Theorem old_pipeline_all_vcs_valid : log_valid no_pred old_value_nl [stale_guard_vc;call_pre_vc;call_pre_vc].
Proof. constructor; [exact stale_guard_vc_valid|]. repeat constructor; exact call_pre_vc_valid. Qed.
Lemma call_effect_is_frame_preserving : call_frame_effect call_before_world one_permission call_after_world.
Proof.
  constructor.
  - intros a [Own Not]; contradiction.
  - intros a [Own Not]; contradiction.
  - reflexivity.
Qed.
Lemma residual_symbolic_model : symbolic_models no_pred (fun _ => 0) (freeze stale_residual)
  (transfer call_before_world one_permission).
Proof.
  split; [exists (fun _ => False); split; intros a H; contradiction|].
  split; [constructor|]. split; constructor.
Qed.
Lemma postcondition_really_holds : production_meaning no_pred old_value_nl (fun _ => 0) call_after_world post_body one_permission.
Proof.
  exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
  split; [intro a; cbn; tauto|]. split; [exact new_cell_holds|intros a F; contradiction].
Qed.
Theorem repaired_post_with_successful_continuation : exists po,
  subperm po (subtract_perm (wperm call_before_world) one_permission) /\
  production_success no_pred old_value_nl (fun _ => 0) call_after_world po one_permission pass_arm.
Proof.
  eapply (@produce_call_post_sound no_pred old_value_nl (fun _ => 0) no_solver stale_residual call_before_world one_permission
    call_after_world post_body one_permission [] pass_arm []).
  - exact no_solver_sound.
  - intros id args; apply emp_local.
  - exact call_effect_is_frame_preserving.
  - exact residual_symbolic_model.
  - split; [constructor|discriminate].
  - exact postcondition_really_holds.
  - intros a H; exact H.
  - intros a Own [Other Not]; contradiction.
  - exact pass_arm_preserves.
  - reflexivity.
  - constructor.
Qed.
