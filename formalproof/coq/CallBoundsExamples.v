From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds
  MemoryFrame ReturnCall FreshCall ConsumeBounds CallBounds SourceExamples CallBoundaryExamples FreshCallExamples.
Import ListNotations.
Lemma result_updater_scoped : call_updater_scoped result_updater.
Proof.
  intros code before event after n Bb Ba Bargs Bd Br.
  unfold result_updater; destruct (eta (freeze before)); [intros x H; contradiction|].
  cbn; intros x H; repeat rewrite in_app_iff in H; cbn in H.
  unfold below in Bd,Br; firstorder.
Qed.
Theorem fresh_call_example_bounded : exists out w' local_log after_log,
  agrees_below 0 (fun _ => 0) (assign_symbol (fun _ => 0) 0 42) /\
  concrete_write call_after_world 1 0 42 w' /\
  models no_pred result_nl (assign_symbol (fun _ => 0) 0 42) out w' /\ heap_wf (freeze out) /\
  bounded_state 1 out /\ In (Storage (Cell (Lit 1) 0 (Some (Sym 0)))) (h (freeze out)) /\
  pass_arm out local_log = (true,after_log) /\
  log_valid no_pred result_nl local_log /\ log_valid no_pred result_nl after_log.
Proof.
  eapply (@fresh_call_sound_bounded no_pred result_nl (fun _ => 0) (fun _ _ => false) no_solver result_updater
    0 old_call_state old_call_state 10 20 [] (Lit 1) 0 0 fresh_pre PlanAtom fresh_post concrete_return42
    call_before_world 42 call_after_world [] (fun _ => pass_arm) fresh_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact concrete_return42_contract.
  - apply result_updater_sound.
  - exact result_updater_scoped.
  - exact fresh_entry_models.
  - exact fresh_entry_models.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; cbn in H; destruct H as [<-|[]]; lia.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact fresh_log_valid.
  - split; [reflexivity|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.

(* This is a scope counterexample, not a false soundness claim about consume:
   existential matching can place a chosen symbol in pi. Its allocation must
   therefore be accounted for before continuing with a fresh-name supply. *)
Definition existential_true := QExists (QAtom (QRelation (fun _ => True) [QBound 0])).
Definition out_of_range_plan := PlanWitness (QFree (Sym 9)) PlanAtom.
Definition out_of_range_fact := sprop_relation (fun _ => True) [Sym 9].
Definition out_of_range_chosen := ConditionalConsume.FSpine (ConsumeSplit.CPure out_of_range_fact).
Example normalization_tracks_witness_symbols :
  normalize_control [] existential_true out_of_range_plan = Some out_of_range_chosen /\
  control_vars out_of_range_chosen = [9].
Proof. split; reflexivity. Qed.
Example unallocated_witness_fails_scope : ~below 1 (plan_vars out_of_range_plan).
Proof. intro B; specialize (B 9 ltac:(left; reflexivity)); cbn in B; lia. Qed.
Example in_scope_witness_remains_in_scope :
  below 1 (control_vars (ConditionalConsume.FSpine
    (ConsumeSplit.CPure (sprop_relation (fun _ => True) [Sym 0])))).
Proof. intros x H; cbn in H; destruct H as [<-|[]]; lia. Qed.
