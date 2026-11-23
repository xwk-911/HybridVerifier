From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume QuantifiedAssertions QuantifiedSupport ResourceProduction ProductionBinders
  MemoryFrame WriteCPS WriteBounds AssignmentCPS ReturnCall CallBounds CallArguments TemplateCall SourceCall ProgramExec
  HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridSourceCall HybridProgram
  SourceExamples CallBoundaryExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples.
Import ListNotations.
Definition hybrid_bit_impl : function_semantics := fun _=>choose_bit 40.
Definition no_private : list nat -> world -> permission := fun _ _ _=>False.
Definition keep_nothing : private_selector := fun _ _ _=>false.
Definition hybrid_bit_specs : hybrid_specification_table := fun _=>HybridFunctionSpec
  parameter_pre parameter_post choose_atom keep_nothing no_private.
Lemma hybrid_bit_contract fn : hybrid_declared_contract no_pred parameter_nl hybrid_bit_impl fn no_private parameter_pre parameter_post.
Proof.
  intros rho values w pc Sub Pre.
  destruct (bit_hybrid_contract rho values w pc Sub Pre) as [Exists All]; split; [exact Exists|].
  intros v middle Step; destruct (All v middle Step) as [pp [Effect [Post [Subp D]]]]; exists pp; split.
  - constructor; [intros a F; contradiction|intros a F; contradiction|exact (protected_environment Effect)].
  - split; [exact Post|]. split; [exact Subp|intros a Own F; contradiction].
Qed.
Lemma hybrid_bit_interfaces : hybrid_interfaces no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs hybrid_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact hybrid_bit_contract.
  - intro fn; exact choose_atom_scoped.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
Qed.
Definition hybrid_caller_state := State(Snapshot true [] [private_cell] [] [(3,Lit 1)] []) [].
Lemma hybrid_caller_model : models no_pred parameter_nl (fun _=>0) hybrid_caller_state caller_world.
Proof.
  destruct caller_model as [H [O [G [P N]]]].
  split; [exact H|]. split; [constructor|]. split; [exact G|]. split; constructor.
Qed.
Definition hybrid_bit_program := PSeq (PCall 10 40 [CAtom(EValue(Lit 1))] 3 0)
  (PIf (CAtom (ELocal 3 0))
    (PAssign 11 (LocalLvalue 3) (CAtom (EValue (Lit 11))) 0)
    (PAssign 12 (LocalLvalue 3) (CAtom (EValue (Lit 22))) 0)).
Definition hybrid_bit_fact := sprop_relation successor [Sym 1;Sym 0].
Definition hybrid_bit_before_return := Snapshot true [NLAtom 1 [Sym 0;Lit 1]] [Storage (Cell (Lit 1) 0 (Some (Sym 1)))] [] [(3,Lit 1)] [hybrid_bit_fact].
Definition hybrid_bit_after_return := State (Snapshot true [] [Storage (Cell (Lit 1) 0 (Some (Sym 0)))] [] [(3,Lit 1)] [hybrid_bit_fact]) [].
Definition hybrid_bit_after_read := add_optimistic hybrid_bit_after_return (Lit 1) 0 (Sym 2).
Definition hybrid_bit_true := assume hybrid_bit_after_read (truthy (Sym 2)).
Definition hybrid_bit_false := assume hybrid_bit_after_read (sprop_not (truthy (Sym 2))).
Definition hybrid_bit_pre_vc := HVC 0 (freeze hybrid_caller_state) (fun _ w => holds_in emp w).
Definition hybrid_bit_nl_vc := HVC 0 (freeze hybrid_caller_state) (hybrid_goal no_pred parameter_nl (WithNL(NLAtom 0 [Lit 1]) QEmp)).
Definition hybrid_bit_return_vc := HVC 0 hybrid_bit_before_return (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition hybrid_bit_read_vc := HVC 0 (freeze hybrid_bit_after_return) (read_access (Lit 1) 0).
Definition hybrid_bit_true_vc := HVC 0 (freeze hybrid_bit_true) (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition hybrid_bit_false_vc := HVC 0 (freeze hybrid_bit_false) (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition hybrid_bit_log := [hybrid_bit_false_vc;hybrid_bit_false_vc;hybrid_bit_true_vc;hybrid_bit_true_vc;hybrid_bit_read_vc;hybrid_bit_return_vc;hybrid_bit_return_vc;hybrid_bit_pre_vc;hybrid_bit_pre_vc;hybrid_bit_nl_vc].
Example hybrid_bit_program_executes_all_symbolic_branches :
  exec_hybrid_program no_pred parameter_nl (fun _ _ => false) no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0 hybrid_caller_state
    hybrid_bit_program 0 [] (fun _ => pass_arm) = (true,hybrid_bit_log).
Proof. reflexivity. Qed.
Lemma storage_vc_from_chunk snapshot a T v : In (Storage (Cell a T (Some v))) (h snapshot) ->
  vc_valid no_pred parameter_nl (HVC 0 snapshot (StorageConsume.cell_goal no_pred (Cell a T None))).
Proof.
  intros Member rho w Model.
  destruct (@snapshot_resource_holds no_pred parameter_nl rho snapshot w
    (Storage (Cell a T (Some v)))) as [p [Sub H]]; [exact Model|left; exact Member|].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission (denote rho a) T (denote rho v) (wmem w) p H).
Qed.
Lemma hybrid_bit_log_valid : log_valid no_pred parameter_nl hybrid_bit_log.
Proof.
  apply Forall_forall; intros vc Hin; cbn in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]].
  - apply (@storage_vc_from_chunk (freeze hybrid_bit_false) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze hybrid_bit_false) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze hybrid_bit_true) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - apply (@storage_vc_from_chunk (freeze hybrid_bit_true) (Lit 1) 0 (Sym 0)); left; reflexivity.
  - intros rho w Model.
    pose proof (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_bit_after_return) w
      (Storage (Cell (Lit 1) 0 (Some (Sym 0)))) Model ltac:(left; left; reflexivity)) as H.
    pose proof (@storage_holds_cell no_pred rho w (Cell (Lit 1) 0 (Some (Sym 0))) H) as [Own [Nonzero Value]].
    split; [exact Own|]. split; [exact Nonzero|]. exists (rho 0); exact Value.
  - apply (@storage_vc_from_chunk hybrid_bit_before_return (Lit 1) 0 (Sym 1)); left; reflexivity.
  - apply (@storage_vc_from_chunk hybrid_bit_before_return (Lit 1) 0 (Sym 1)); left; reflexivity.
  - intros rho w Model; exists (fun _ => False); split; intros a H; contradiction.
  - intros rho w Model; exists (fun _ => False); split; intros a H; contradiction.
  - intros rho w Model.
    pose proof (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_caller_state) w private_cell Model
      ltac:(left; left; reflexivity)) as H.
    pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Lit 7))) H) as [Own [N Value]].
    exists (fun _=>False); split; [intros a F; contradiction|]. split.
    + split; [exact Own|]. split; [exact N|exists 7; exact Value].
    + intros a F; contradiction.
Qed.
Theorem hybrid_bit_program_sound : program_result no_pred parameter_nl hybrid_bit_impl (fun _ => 0)
  caller_world 0 hybrid_bit_program (fun _ => pass_arm).
Proof.
  eapply (@exec_hybrid_program_sound hybrid_bit_program no_pred parameter_nl hybrid_bit_impl (fun _ _ => false) no_solver
    empty_write_updater empty_call_updater hybrid_bit_specs 0 hybrid_caller_state caller_world (fun _ => 0) 0 []
    (fun _ => pass_arm) hybrid_bit_log).
  - exact hybrid_bit_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact hybrid_bit_program_executes_all_symbolic_branches.
  - exact hybrid_bit_log_valid.
Qed.
Definition hybrid_bit_zero_world := written_world (written_world caller_world 1 0 1) 1 0 0.
Definition hybrid_bit_one_world := written_world (written_world caller_world 1 0 2) 1 0 1.
Definition hybrid_bit_zero_final := written_world hybrid_bit_zero_world 1 0 22.
Definition hybrid_bit_one_final := written_world hybrid_bit_one_world 1 0 11.
Lemma hybrid_bit_zero_trace : program_runs hybrid_bit_impl (fun _ => 0) caller_world hybrid_bit_program hybrid_bit_zero_final.
Proof.
  eapply PR_seq with (w1:=hybrid_bit_zero_world).
  - eapply PR_call with (values:=[1]) (address:=1) (result:=0) (middle:=written_world caller_world 1 0 1).
    + constructor; [constructor; constructor|constructor].
    + reflexivity.
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [left; reflexivity|].
      econstructor; [reflexivity|discriminate|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply PR_if_false.
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + apply PR_assign; exists 1,22; split; [constructor; reflexivity|].
      split; [constructor; constructor|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.
Lemma hybrid_bit_one_trace : program_runs hybrid_bit_impl (fun _ => 0) caller_world hybrid_bit_program hybrid_bit_one_final.
Proof.
  eapply PR_seq with (w1:=hybrid_bit_one_world).
  - eapply PR_call with (values:=[1]) (address:=1) (result:=1) (middle:=written_world caller_world 1 0 2).
    + constructor; [constructor; constructor|constructor].
    + reflexivity.
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
      econstructor; [reflexivity|discriminate|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply PR_if_true with (v:=1).
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + discriminate.
    + apply PR_assign; exists 1,11; split; [constructor; reflexivity|].
      split; [constructor; constructor|econstructor; [reflexivity|discriminate|reflexivity]].
Qed.
Theorem both_nondeterministic_results_are_covered :
  program_post no_pred parameter_nl (fun _ => 0) 0 hybrid_bit_zero_final (fun _ => pass_arm) /\
  program_post no_pred parameter_nl (fun _ => 0) 0 hybrid_bit_one_final (fun _ => pass_arm).
Proof. split; apply (proj2 hybrid_bit_program_sound); auto using hybrid_bit_zero_trace,hybrid_bit_one_trace. Qed.
Example concrete_results_are_distinct :
  wmem hybrid_bit_zero_final 1=Some(0,Some 22) /\ wmem hybrid_bit_one_final 1=Some(0,Some 11).
Proof. split; reflexivity. Qed.

Definition hybrid_bit_bad_program := PSeq (PCall 10 40 [CAtom(EValue(Lit 1))] 3 0)
  (PIf (CAtom (ELocal 3 0))
    (PAssign 11 (DerefLvalue (CAtom (EValue (Lit 0)))) (CAtom (EValue (Lit 11))) 0)
    (PAssign 12 (LocalLvalue 3) (CAtom (EValue (Lit 22))) 0)).
Definition hybrid_bit_bad_vc := HVC 0 (freeze hybrid_bit_true) (StorageConsume.cell_goal no_pred (Cell (Lit 0) 0 None)).
Definition hybrid_bit_bad_log := [hybrid_bit_false_vc;hybrid_bit_false_vc;hybrid_bit_bad_vc;hybrid_bit_bad_vc;hybrid_bit_read_vc;hybrid_bit_return_vc;hybrid_bit_return_vc;hybrid_bit_pre_vc;hybrid_bit_pre_vc;hybrid_bit_nl_vc].
Example unsafe_nondeterministic_branch_generates_obligations :
  exec_hybrid_program no_pred parameter_nl (fun _ _ => false) no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0 hybrid_caller_state
    hybrid_bit_bad_program 0 [] (fun _ => pass_arm) = (true,hybrid_bit_bad_log).
Proof. reflexivity. Qed.
Definition bad_valuation : valuation := fun x=>if Nat.eq_dec x 1 then 2 else 1.
Lemma reachable_true_branch_model : snapshot_models no_pred parameter_nl bad_valuation
  (freeze hybrid_bit_true) hybrid_bit_one_world.
Proof.
  split.
  - exists one_permission; split; [intros a H; exact H|].
    exists one_permission,(fun _ => False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a H; contradiction.
  - split.
    + constructor; [|constructor]. exists one_permission; split; [intros a H; exact H|].
      split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [constructor; [reflexivity|constructor]|]. split; [|constructor].
      constructor; [discriminate|]. constructor; [discriminate|]. constructor; [reflexivity|constructor].
Qed.
Theorem one_safe_result_does_not_validate_the_call : ~log_valid no_pred parameter_nl hybrid_bit_bad_log.
Proof.
  intro Valid; apply Forall_forall with (x:=hybrid_bit_bad_vc) in Valid; [|cbn; auto].
  destruct (Valid bad_valuation hybrid_bit_one_world reachable_true_branch_model) as [pc [Sub [Nonzero Rest]]].
  apply Nonzero; reflexivity.
Qed.

Definition invalid_argument_program := PCall 10 40 [CAtom(ERead(EValue(Lit 0)) 0)] 3 0.
Definition invalid_argument_result := exec_hybrid_program no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 hybrid_caller_state invalid_argument_program 0 [] (fun _=>pass_arm).
Definition invalid_argument_vc := HVC 0 (freeze hybrid_caller_state) (read_access (Lit 0) 0).
Example invalid_argument_keeps_its_original_read_vc : In invalid_argument_vc (snd invalid_argument_result).
Proof. vm_compute; repeat (first [left; reflexivity|right]). Qed.
Example invalid_argument_can_finish_symbolic_execution : fst invalid_argument_result=true.
Proof. reflexivity. Qed.
Theorem invalid_argument_is_rejected_by_the_full_log : ~log_valid no_pred parameter_nl (snd invalid_argument_result).
Proof.
  intro Valid; apply Forall_forall with (x:=invalid_argument_vc) in Valid; [|exact invalid_argument_keeps_its_original_read_vc].
  destruct (Valid (fun _=>0) caller_world hybrid_caller_model) as [Own [Nonzero Rest]]; apply Nonzero; reflexivity.
Qed.
