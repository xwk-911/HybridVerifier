From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume StorageConsume
  PredicatePrecision ConsumeSplit ConsumeFrame ConsumeSpineCPS SourceExamples StorageExamples.
Import ListNotations.

Definition choice_pred : pred_interpretation := fun _ _ => ambiguous.
Definition choice_cell := Cell (Lit 2) 0 (Some (Lit 9)).
Definition first_cell := Cell (Lit 1) 0 (Some (Lit 7)).
Definition choice_entry := State (Snapshot true [] [Predicate 0 []; Storage choice_cell] [] [] []) [].
Definition choice_formula := CSep (CResource (Predicate 0 [])) (CResource (Storage first_cell)).
Definition original_retention : precision_policy := fun _ _ => true.
Definition choice_goal : valuation -> world -> Prop := fun _ w => holds_in (sep ambiguous A) w.
Definition choice_top_vc := HVC 0 (freeze choice_entry) choice_goal.
Definition choice_cell_vc := HVC 0 (freeze choice_entry) (cell_goal choice_pred first_cell).
Definition checked_entry := State (freeze choice_entry) [choice_top_vc].
Definition checked_exit := State (freeze choice_entry) [choice_cell_vc; choice_top_vc].
Definition choice_world := World two_memory (union_perm one two) (fun _ => None).
Lemma choice_entry_models : models choice_pred read_nl rho_entry choice_entry choice_world.
Proof.
  unfold models,snapshot_models,choice_entry; cbn. split.
  - exists (union_perm one two); split; [intros a H; exact H|].
    exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|].
    split; [left; exact A_one|]. exists two,(fun _ => False); split.
    + intros a H F; contradiction.
    + split; [intro a; cbn; tauto|]. split; [exact B_two|intros a H; contradiction].
  - repeat split; constructor.
Qed.
Lemma entry_formula_from_snapshot rho w :
  snapshot_models choice_pred read_nl rho (freeze choice_entry) w -> holds_in (sep ambiguous B) w.
Proof.
  intros [[p [Sub [pp [pt [D [J [P [pb [pe [Dt [Jt [Bholds Empty]]]]]]]]]]]] Rest].
  exists (union_perm pp pb); split.
  - intros a [Hp|Hb]; apply Sub,J; [left; exact Hp|right; apply Jt; auto].
  - exists pp,pb; split.
    + intros a Hp Hb; apply (D a Hp),Jt; auto.
    + split; [intro a; reflexivity|auto].
Qed.
Theorem choice_top_vc_valid : vc_valid choice_pred read_nl choice_top_vc.
Proof.
  intros rho w M. destruct (entry_formula_from_snapshot rho w M) as [p [Sub H]].
  exists p; split; [exact Sub|apply entry_entails_consumed_formula; exact H].
Qed.
Theorem choice_cell_vc_valid : vc_valid choice_pred read_nl choice_cell_vc.
Proof.
  intros rho w M. apply (@holds_in_sep_right ambiguous A w).
  exact (choice_top_vc_valid rho w M).
Qed.
Theorem choice_trace_vcs_valid : log_valid choice_pred read_nl [choice_cell_vc;choice_top_vc].
Proof. constructor; [exact choice_cell_vc_valid|]. constructor; [exact choice_top_vc_valid|constructor]. Qed.

(* Only ordinary successful solver answers are required: p()=p(), and 2<>1.
   The rejected value/address match is derived from solver soundness. *)
Theorem original_split_retains_wrong_frame check :
  symcheck_sound check -> check [] (sprop_terms_eq [] []) = true ->
  check [] (sprop_not (sprop_eq (Lit 2) (Lit 1))) = true ->
  consume_split choice_pred original_retention check checked_entry
    [Predicate 0 [];Storage choice_cell] [] choice_formula [choice_top_vc] =
    Consumed (ConsumeAnswer checked_exit [Storage choice_cell] [] [choice_cell_vc;choice_top_vc]).
Proof.
  intros Sound Match Neq.
  assert (check [] (sprop_and (sprop_eq (Lit 1) (Lit 2)) (sprop_eq (Lit 7) (Lit 9))) = false) as NoMatch.
  { eapply impossible_check_false with (rho:=rho_entry); [exact Sound|constructor|cbn; intros [E _]; discriminate]. }
  cbn. unfold split_predicate,heap_rem_pred; cbn. rewrite Match; cbn.
  unfold split_storage,rem_access; cbn. rewrite NoMatch; cbn.
  unfold keep_access,keep_access_original; cbn. rewrite Neq; reflexivity.
Qed.
Theorem guarded_split_drops_wrong_frame check : check [] (sprop_terms_eq [] []) = true ->
  consume_split choice_pred conservative_policy check checked_entry
    [Predicate 0 [];Storage choice_cell] [] choice_formula [choice_top_vc] =
    Consumed (ConsumeAnswer checked_exit [] [] [choice_cell_vc;choice_top_vc]).
Proof.
  intro Match.
  cbn. unfold split_predicate,heap_rem_pred; cbn. rewrite Match; reflexivity.
Qed.
Theorem original_retention_has_no_precision_certificate : ~policy_sound choice_pred original_retention.
Proof.
  intro H; apply ambiguous_not_precise. exact (H 0 [] rho_entry eq_refl).
Qed.
Theorem guarded_residual_holds_for_actual_target p :
  sep ambiguous A two_memory p ->
  symbolic_models choice_pred rho_entry (freeze (with_heaps checked_exit [] [])) (transfer choice_world p).
Proof.
  intro Target. unfold symbolic_models,with_heaps,checked_exit,choice_entry,transfer; cbn.
  split.
  - exists (fun _ => False); split; intros a H; contradiction.
  - repeat split; constructor.
Qed.

Theorem all_vcs_valid_but_old_frame_invalid check :
  symcheck_sound check -> check [] (sprop_terms_eq [] []) = true ->
  check [] (sprop_not (sprop_eq (Lit 2) (Lit 1))) = true ->
  models choice_pred read_nl rho_entry choice_entry choice_world /\
  log_valid choice_pred read_nl [choice_cell_vc;choice_top_vc] /\
  consume_split choice_pred original_retention check checked_entry
    [Predicate 0 [];Storage choice_cell] [] choice_formula [choice_top_vc] =
    Consumed (ConsumeAnswer checked_exit [Storage choice_cell] [] [choice_cell_vc;choice_top_vc]) /\
  ~ holds_in (sep (sep ambiguous A) B) choice_world.
Proof.
  intros Sound Match Neq; split; [exact choice_entry_models|].
  split; [exact choice_trace_vcs_valid|]. split.
  - apply original_split_retains_wrong_frame; assumption.
  - intros [p [_ Impossible]]; exact (consumed_formula_cannot_frame_B Impossible).
Qed.


Definition choice_pred_vc := HVC 0 (freeze choice_entry) (predicate_goal choice_pred 0 []).
Lemma choice_pred_vc_valid : vc_valid choice_pred read_nl choice_pred_vc.
Proof.
  intros rho w M. change (holds_in (resource_meaning choice_pred rho (Predicate 0 [])) w).
  eapply snapshot_resource_holds; [exact M|]. left; cbn; auto.
Qed.
Definition fully_checked_log := [choice_cell_vc;choice_pred_vc;choice_top_vc].
Lemma fully_checked_log_valid : log_valid choice_pred read_nl fully_checked_log.
Proof.
  constructor; [exact choice_cell_vc_valid|]. constructor; [exact choice_pred_vc_valid|].
  constructor; [exact choice_top_vc_valid|constructor].
Qed.
Example complete_spine_no_solver_run :
  consume_spine_cps choice_pred conservative_policy no_solver choice_entry choice_formula [] pass_arm =
    (true,fully_checked_log).
Proof. reflexivity. Qed.
Theorem complete_spine_no_solver_sound : exists pc out local_log,
  subperm pc (wperm choice_world) /\ spine_meaning choice_pred rho_entry choice_formula (wmem choice_world) pc /\
  symbolic_models choice_pred rho_entry (freeze out) (transfer choice_world pc) /\
  pass_arm out local_log = (true,fully_checked_log) /\ log_valid choice_pred read_nl local_log.
Proof.
  eapply (@consume_spine_sound choice_pred read_nl rho_entry conservative_policy no_solver choice_entry choice_world
    choice_formula [] pass_arm fully_checked_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact choice_entry_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact complete_spine_no_solver_run.
  - exact fully_checked_log_valid.
Qed.
