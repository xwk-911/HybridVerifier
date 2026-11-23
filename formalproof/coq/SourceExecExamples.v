From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume MemoryFrame WriteCPS WriteBounds AssignmentCPS AssignmentExamples SourceExec SourceExamples.
Import ListNotations.
Definition second_rhs := CAtom (EValue (Lit 11)).
Definition source_example := SSeq (SAssign 10 (LocalLvalue 3) assign_rhs 0)
  (SIf (CAtom (EValue (Lit 1))) (SAssign 11 (LocalLvalue 3) second_rhs 0) SSkip).
Definition second_vc := HVC 0 (freeze (assume assign_exit (truthy (Lit 1))))
  (cell_goal no_pred (Cell (Sym 0) 0 None)).
Definition source_example_log := [second_vc;second_vc;assign_vc;assign_vc].
Example source_example_runs_symbolically :
  source_exec no_pred no_solver empty_write_updater 0 assign_entry source_example 1 [] (fun _ => pass_arm) =
  (true,source_example_log).
Proof. reflexivity. Qed.
Lemma second_write_vc_valid_without_nl : vc_valid no_pred read_nl second_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred read_nl rho (freeze (assume assign_exit (truthy (Lit 1)))) w
    (Storage (Cell (Sym 0) 0 (Some (Lit 9)))) Model ltac:(left; left; reflexivity)) as R.
  destruct R as [p [Sub Cell]]. exists p; split; [exact Sub|].
  exact (@initialized_implies_permission (rho 0) 0 9 (wmem w) p Cell).
Qed.
Lemma source_example_log_valid : log_valid no_pred read_nl source_example_log.
Proof.
  constructor; [exact second_write_vc_valid_without_nl|].
  constructor; [exact second_write_vc_valid_without_nl|exact assign_log_valid].
Qed.
Theorem source_example_sound : execution_result no_pred read_nl rho_entry w_entry 1 source_example (fun _ => pass_arm).
Proof.
  eapply (@source_exec_sound source_example no_pred read_nl rho_entry no_solver empty_write_updater 0 assign_entry w_entry 1 []
    (fun _ => pass_arm) source_example_log).
  - exact no_solver_sound.
  - exact no_pred_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - exact assign_entry_models.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; cbn in H; destruct H as [<-|[<-|[<-|[]]]]; lia.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact source_example_runs_symbolically.
  - exact source_example_log_valid.
Qed.
Definition first_world := written_world w_entry 1 0 9.
Definition final_world := written_world first_world 1 0 11.
Example source_example_concrete_run : source_runs rho_entry w_entry source_example final_world.
Proof.
  eapply Run_seq with (w1:=first_world).
  - apply Run_assign. exists 1,9; split; [constructor; reflexivity|].
    split; [constructor; constructor|]. econstructor; [reflexivity|discriminate|reflexivity].
  - eapply Run_if_true with (v:=1); [constructor; constructor|discriminate|].
    apply Run_assign. exists 1,11; split; [constructor; reflexivity|].
    split; [constructor; constructor|]. econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Example source_example_final_memory : wmem final_world 1 = Some (0,Some 11).
Proof. reflexivity. Qed.
