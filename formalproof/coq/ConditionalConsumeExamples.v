From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval
  PredicateConsume StorageConsume PredicatePrecision ConsumeSplit ConsumeFrame ConditionalConsume QuantifiedAssertions QuantifiedControl SourceExamples.
Import ListNotations.

Definition empty_control_entry := State (Snapshot true [] [] [] [] []) [].
Definition null_cell := Cell (Lit 0) 0 None.
Definition conditional_target := FSequence (FSpine (CPure sprop_true))
  (FConditional (Lit 1) (FSpine CEmp) (FSpine (CResource (Storage null_cell)))).
Definition conditional_top_vc := HVC 0 (freeze empty_control_entry) (control_goal no_pred conditional_target).
Definition conditional_pure_vc := HVC 0 (freeze empty_control_entry) (fun rho _ => prop_meaning sprop_true rho).
Definition impossible_snapshot := Snapshot true [] [] [] [] [sprop_not (truthy (Lit 1));sprop_true].
Definition unreachable_null_vc := HVC 0 impossible_snapshot (cell_goal no_pred null_cell).
Definition conditional_log := [unreachable_null_vc;conditional_pure_vc;conditional_top_vc].
Example conditional_consume_order_and_log :
  consume_control_cps no_pred conservative_policy no_solver empty_control_entry conditional_target [] pass_arm
    = (true,conditional_log).
Proof. reflexivity. Qed.

Lemma conditional_top_valid : vc_valid no_pred read_nl conditional_top_vc.
Proof.
  intros rho w M; exists (fun _ => False); split; [intros a F; contradiction|].
  exists (fun _ => False),(fun _ => False); split; [intros a F; contradiction|].
  split; [intro a; cbn; tauto|]. split; [split; [exact I|intros a F; contradiction]|intros a F; contradiction].
Qed.
Lemma unreachable_null_valid : vc_valid no_pred read_nl unreachable_null_vc.
Proof.
  intros rho w [_ [_ [_ [Path _]]]]. inversion Path as [|P ps FalseGuard Rest]; subst.
  cbn in FalseGuard. exfalso; apply FalseGuard; discriminate.
Qed.
Lemma conditional_log_valid : log_valid no_pred read_nl conditional_log.
Proof.
  constructor; [exact unreachable_null_valid|]. constructor; [intros rho w M; exact I|].
  constructor; [exact conditional_top_valid|constructor].
Qed.
Definition empty_control_world := World (fun _ => None) (fun _ => False) (fun _ => None).
Lemma empty_control_models rho : models no_pred read_nl rho empty_control_entry empty_control_world.
Proof.
  split.
  - exists (fun _ => False); split; [intros a F; contradiction|intros a F; contradiction].
  - split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Theorem conditional_consume_sound_example rho : exists pc out local_log after_log,
  subperm pc (wperm empty_control_world) /\ control_meaning no_pred rho conditional_target (wmem empty_control_world) pc /\
  symbolic_models no_pred rho (freeze out) (transfer empty_control_world pc) /\
  pass_arm out local_log = (true,after_log) /\ log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl after_log.
Proof.
  eapply (@consume_control_sound no_pred read_nl rho conservative_policy no_solver empty_control_entry empty_control_world
    conditional_target [] pass_arm conditional_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - apply empty_control_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact conditional_consume_order_and_log.
  - exact conditional_log_valid.
Qed.

(* A merely sound solver may miss the constant guard. Precise mode then refuses
   the missing dead-arm resource. Hybrid mode records conditional obligations. *)
Example precise_unknown_guard_can_fail :
  fst (consume_control_cps no_pred conservative_policy no_solver
    (with_mode empty_control_entry false) conditional_target [] pass_arm) = false.
Proof. reflexivity. Qed.

(* The existential witness is shared by the conditional guard. The unchosen
   alternative can contain a contradictory resource without invalidating the
   concrete true branch, but its generated VC must remain in the global log. *)
Definition quantified_guard_target := QExists (QIf (QBound 0)
  (QOr QEmp (QAtom (QRelation (fun _ => False) [])))
  (QAtom (QData (QFree (Lit 0)) 0 None))).
Definition quantified_guard_plan := PlanWitness (QFree (Lit 1))
  (PlanIf (PlanLeft PlanAtom) PlanAtom).
Definition guard_chosen := FConditional (Lit 1) (FSpine CEmp) (FSpine (CResource (Storage null_cell))).
Definition guard_original_vc := HVC 0 (freeze empty_control_entry) (assertion_goal no_pred quantified_guard_target).
Definition guard_chosen_vc := HVC 0 (freeze empty_control_entry) (control_goal no_pred guard_chosen).
Definition guard_null_vc := HVC 0 (Snapshot true [] [] [] [] [sprop_not (truthy (Lit 1))]) (cell_goal no_pred null_cell).
Definition guard_log := [guard_null_vc;guard_chosen_vc;guard_original_vc].
Example quantified_guard_normalizes : normalize_control [] quantified_guard_target quantified_guard_plan = Some guard_chosen.
Proof. reflexivity. Qed.
Example quantified_guard_runs : consume_assertion no_pred conservative_policy no_solver empty_control_entry
  quantified_guard_target quantified_guard_plan [] pass_arm = (true,guard_log).
Proof. reflexivity. Qed.
Lemma quantified_guard_log_valid : log_valid no_pred read_nl guard_log.
Proof.
  constructor.
  - intros rho w [_ [_ [_ [Path _]]]]. inversion Path as [|P ps FalseGuard Rest]; subst.
    cbn in FalseGuard; exfalso; apply FalseGuard; discriminate.
  - constructor.
    + intros rho w M; exists (fun _ => False); split; intros a F; contradiction.
    + constructor; [|constructor]. intros rho w M.
      exists (fun _ => False); split; [intros a F; contradiction|].
      exists 1; left; intros a F; contradiction.
Qed.
Theorem quantified_conditional_consume_sound rho : exists pc out local_log after_log,
  subperm pc (wperm empty_control_world) /\ formula_meaning no_pred rho [] quantified_guard_target (wmem empty_control_world) pc /\
  symbolic_models no_pred rho (freeze out) (transfer empty_control_world pc) /\
  pass_arm out local_log = (true,after_log) /\ log_valid no_pred read_nl local_log /\ log_valid no_pred read_nl after_log.
Proof.
  eapply (@consume_assertion_sound no_pred read_nl rho conservative_policy no_solver empty_control_entry empty_control_world
    quantified_guard_target quantified_guard_plan [] pass_arm guard_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - apply empty_control_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact quantified_guard_runs.
  - exact quantified_guard_log_valid.
Qed.
