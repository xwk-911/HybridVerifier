From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume
  PredicatePrecision ConsumeSplit ConsumeFrame ConditionalConsume QuantifiedAssertions QuantifiedControl
  StorageConsume ConsumeStorageCPS ResourceProduction ProduceCPS MemoryFrame CallBoundary ContractCall SourceExamples CallBoundaryExamples.
Import ListNotations.

Definition identity_effect (w w' : world) := w'=w.
Lemma identity_external_contract : external_contract no_pred old_value_nl identity_effect QEmp ProdEmp.
Proof.
  intros rho w pc Sub Pre; split; [exists w; reflexivity|].
  intros w' E; unfold identity_effect in E; subst w'.
  exists (fun _ => False); split.
  - constructor; [intros a H; reflexivity|intros a H; exact (proj1 H)|reflexivity].
  - split; [intros a H; contradiction|]. split; [intros a H; contradiction|intros a H; contradiction].
Qed.
Definition identity_call_log :=
  [HVC 0 (freeze old_call_state) (control_goal no_pred (FSpine CEmp));
   HVC 0 (freeze old_call_state) (assertion_goal no_pred QEmp)].
Example identity_contract_execution :
  contract_call no_pred (fun _ _ => false) no_solver old_call_state QEmp PlanAtom ProdEmp [] pass_arm
    = (true,identity_call_log).
Proof. reflexivity. Qed.
Lemma identity_call_log_valid : log_valid no_pred old_value_nl identity_call_log.
Proof.
  repeat constructor; intros rho w Model; exists (fun _ => False); split; intros a H; contradiction.
Qed.
Theorem identity_contract_full_post_model : exists out local_log after_log,
  models no_pred old_value_nl (fun _ => 0) out call_before_world /\ heap_wf (freeze out) /\
  pass_arm out local_log = (true,after_log) /\
  log_valid no_pred old_value_nl local_log /\ log_valid no_pred old_value_nl after_log.
Proof.
  eapply (@contract_call_sound no_pred old_value_nl (fun _ => 0) (fun _ _ => false) no_solver
    old_call_state call_before_world call_before_world QEmp PlanAtom ProdEmp identity_effect [] pass_arm identity_call_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact identity_external_contract.
  - exact old_call_state_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact identity_contract_execution.
  - exact identity_call_log_valid.
  - reflexivity.
Qed.

Definition write9_pre := QAtom (QData (QFree (Lit 1)) 0 None).
Definition write9_effect w w' := concrete_write w 1 0 9 w'.
Lemma write9_external_contract : external_contract no_pred old_value_nl write9_effect write9_pre post_body.
Proof.
  intros rho w pc Sub Pre.
  change (undef_data_at 1 0 (wmem w) pc) in Pre.
  destruct Pre as [Nonzero [[old Cell] Footprint]].
  assert (wperm w 1) as Owned by (apply Sub,Footprint; reflexivity).
  split.
  - exists (written_world w 1 0 9); econstructor; eauto.
  - intros w' Step; inversion Step; subst.
    exists (fun a => a=1); split.
    + constructor.
      * apply write_away; intros a [Own Not] Eq; apply Not,Footprint; exact Eq.
      * intros a [Own Not]; exact Own.
      * reflexivity.
    + split.
      * exists (fun a => a=1),(fun _ => False); split; [intros a Ha F; contradiction|].
        split; [intro a; cbn; tauto|]. split.
        -- split; [exact Nonzero|]. split.
           ++ cbn; unfold write; reflexivity.
           ++ intro a; reflexivity.
        -- intros a F; contradiction.
      * split; [intros a ->; exact Owned|].
        intros a Eq [Own Not]; apply Not,Footprint; exact Eq.
Qed.
Definition write9_call_log :=
  [HVC 0 (freeze old_call_state) (cell_goal no_pred (Cell (Lit 1) 0 None));
   HVC 0 (freeze old_call_state) (control_goal no_pred (FSpine (CResource (Storage (Cell (Lit 1) 0 None)))));
   HVC 0 (freeze old_call_state) (assertion_goal no_pred write9_pre)].
Example write9_contract_execution :
  contract_call no_pred (fun _ _ => false) no_solver old_call_state write9_pre PlanAtom post_body [] pass_arm
    = (true,write9_call_log).
Proof. reflexivity. Qed.
Lemma write9_call_log_valid : log_valid no_pred old_value_nl write9_call_log.
Proof. repeat constructor; exact call_pre_vc_valid. Qed.
Theorem write9_contract_full_post_model : exists out local_log after_log,
  models no_pred old_value_nl (fun _ => 0) out call_after_world /\ heap_wf (freeze out) /\
  pass_arm out local_log = (true,after_log) /\
  log_valid no_pred old_value_nl local_log /\ log_valid no_pred old_value_nl after_log.
Proof.
  eapply (@contract_call_sound no_pred old_value_nl (fun _ => 0) (fun _ _ => false) no_solver
    old_call_state call_before_world call_after_world write9_pre PlanAtom post_body write9_effect [] pass_arm write9_call_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact write9_external_contract.
  - exact old_call_state_models.
  - split; [constructor|discriminate].
  - exact pass_arm_preserves.
  - exact write9_contract_execution.
  - exact write9_call_log_valid.
  - econstructor; [reflexivity|discriminate|reflexivity].
Qed.
