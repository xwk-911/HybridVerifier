From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume PredicatePrecision
  ConsumeSplit ConsumeFrame ConsumeSpineCPS QuantifiedAssertions QuantifiedConsumeCPS
  SourceExamples PrecisionExample.
Import ListNotations.

Definition qA := QAtom (QData (QFree (Lit 1)) 0 (Some (QFree (Lit 7)))).
Definition qB := QAtom (QData (QFree (Lit 2)) 0 (Some (QFree (Lit 9)))).
Definition disjunctive_target := QSep (QOr qA qB) qA.
Definition wrong_choice := PlanSep (PlanLeft PlanAtom) PlanAtom.
Definition repeated_A := CSep (CResource (Storage first_cell)) (CResource (Storage first_cell)).
Definition wrong_whole_vc := HVC 0 (freeze choice_entry) (spine_goal choice_pred repeated_A).
Definition wrong_choice_log := [choice_cell_vc;choice_cell_vc;wrong_whole_vc;choice_top_vc].
Example wrong_choice_normalizes : normalize [] disjunctive_target wrong_choice = Some repeated_A.
Proof. reflexivity. Qed.
Example wrong_choice_symbolically_continues :
  consume_quantified choice_pred conservative_policy no_solver choice_entry disjunctive_target wrong_choice [] pass_arm =
    (true,wrong_choice_log).
Proof. reflexivity. Qed.
Lemma repeated_A_impossible m p : ~spine_meaning choice_pred rho_entry repeated_A m p.
Proof.
  intros [pa [pb [D [_ [[_ [_ Own1]] [_ [_ Own2]]]]]]].
  apply (D 1); [apply Own1|apply Own2]; reflexivity.
Qed.
Theorem wrong_choice_whole_vc_invalid : ~vc_valid choice_pred read_nl wrong_whole_vc.
Proof.
  intro V. destruct (V rho_entry choice_world choice_entry_models) as [p [_ H]].
  exact (@repeated_A_impossible (wmem choice_world) p H).
Qed.
Theorem wrong_choice_is_rejected : ~log_valid choice_pred read_nl wrong_choice_log.
Proof.
  unfold log_valid; rewrite Forall_forall; intro Valid.
  apply wrong_choice_whole_vc_invalid,Valid; cbn; auto.
Qed.
Theorem individual_checks_would_miss_bad_choice :
  vc_valid choice_pred read_nl choice_cell_vc /\ vc_valid choice_pred read_nl choice_top_vc /\
  ~vc_valid choice_pred read_nl wrong_whole_vc.
Proof. repeat split; auto using choice_cell_vc_valid,choice_top_vc_valid,wrong_choice_whole_vc_invalid. Qed.

Definition exists_target := QExists (QSep
  (QAtom (QData (QBound 0) 0 (Some (QFree (Lit 7)))))
  (QAtom (QRelation (fun vs => vs = [1]) [QBound 0]))).
Definition exists_plan := PlanWitness (QFree (Lit 1)) (PlanSep PlanAtom PlanAtom).
Definition bound_fact := sprop_relation (fun vs => vs = [1]) [Lit 1].
Definition exists_chosen := CSep (CResource (Storage first_cell)) (CPure bound_fact).
Definition exists_top_vc := HVC 0 (freeze choice_entry) (formula_goal choice_pred exists_target).
Definition exists_chosen_vc := HVC 0 (freeze choice_entry) (spine_goal choice_pred exists_chosen).
Definition exists_pure_vc := HVC 0 (freeze choice_entry) (fun rho _ => prop_meaning bound_fact rho).
Definition exists_log := [exists_pure_vc;choice_cell_vc;exists_chosen_vc;exists_top_vc].
Example shared_existential_witness : normalize [] exists_target exists_plan = Some exists_chosen.
Proof. reflexivity. Qed.
Lemma exists_chosen_vc_valid : vc_valid choice_pred read_nl exists_chosen_vc.
Proof.
  intros rho w M. destruct (choice_cell_vc_valid rho w M) as [p [Sub Cell]].
  exists p; split; [exact Sub|]. exists p,(fun _ => False); split.
  - intros a H F; contradiction.
  - split; [intro a; cbn; tauto|]. split; [exact Cell|]. split; [reflexivity|intros a H; contradiction].
Qed.
Lemma exists_top_vc_valid : vc_valid choice_pred read_nl exists_top_vc.
Proof.
  intros rho w M; destruct (exists_chosen_vc_valid rho w M) as [p [Sub Chosen]].
  exists p; split; [exact Sub|].
  exact (@normalize_sound exists_target choice_pred [] exists_plan rho exists_chosen (wmem w) p shared_existential_witness Chosen).
Qed.
Lemma exists_pure_vc_valid : vc_valid choice_pred read_nl exists_pure_vc.
Proof. intros rho w M; reflexivity. Qed.
Lemma exists_log_valid : log_valid choice_pred read_nl exists_log.
Proof.
  constructor; [exact exists_pure_vc_valid|]. constructor; [exact choice_cell_vc_valid|].
  constructor; [exact exists_chosen_vc_valid|]. constructor; [exact exists_top_vc_valid|constructor].
Qed.
Example existential_consume_runs :
  consume_quantified choice_pred conservative_policy no_solver choice_entry exists_target exists_plan [] pass_arm =
    (true,exists_log).
Proof. reflexivity. Qed.
Theorem existential_consume_sound : exists pc out local_log,
  subperm pc (wperm choice_world) /\ formula_meaning choice_pred rho_entry [] exists_target (wmem choice_world) pc /\
  symbolic_models choice_pred rho_entry (freeze out) (transfer choice_world pc) /\
  pass_arm out local_log = (true,exists_log) /\ log_valid choice_pred read_nl local_log.
Proof.
  eapply (@consume_quantified_sound choice_pred read_nl rho_entry conservative_policy no_solver choice_entry choice_world
    exists_target exists_plan [] pass_arm exists_log).
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - exact choice_entry_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact existential_consume_runs.
  - exact exists_log_valid.
Qed.

Definition nested_target := QExists (QExists (QAtom
  (QRelation (fun vs => vs = [1;2;0]) [QBound 1;QBound 0;QFree (Sym 0)]))).
Definition nested_plan := PlanWitness (QFree (Lit 1))
  (PlanWitness (QBinary Nat.add (QBound 0) (QFree (Lit 1))) PlanAtom).
Example nested_witness_scope : normalize [] nested_target nested_plan = Some
  (CPure (sprop_relation (fun vs => vs = [1;2;0]) [Lit 1;Binary Nat.add (Lit 1) (Lit 1);Sym 0])).
Proof. reflexivity. Qed.
Example out_of_scope_witness_rejected : normalize [] exists_target (PlanWitness (QBound 0) (PlanSep PlanAtom PlanAtom)) = None.
Proof. reflexivity. Qed.
