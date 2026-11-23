From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl
  ResourceProduction ProductionBinders MemoryFrame WriteCPS ReturnCall ProgramExec HybridContracts HybridProgram
  GuardedInvariant LoopBackedge LoopEntry SourceExamples SourceCallExamples HybridContractsExamples
  HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples.
Import ListNotations.
Definition loop_base := State(Snapshot false [] [] [] [(3,Lit 1)] []) [].
Definition old_guards := [truthy(Sym 3);sprop_not(sprop_eq(Lit 1)(Lit 0));truthy(Sym 1);sprop_not(sprop_eq(Lit 1)(Lit 0))].
Definition abstract_entry := State(Snapshot true [NLAtom 0 [Lit 1]]
  [Storage(Cell(Lit 1) 0 (Some(Sym 2)))] [Storage(Cell(Lit 1) 0 (Some(Sym 3)))] [(3,Lit 1)] old_guards) [].
Example actual_double_produce_entry (Q : nat -> continuation) :
  well_formed_guarded no_solver loop_base storage_invariant loop_guard 0 [] Q=Q 4 abstract_entry [].
Proof. reflexivity. Qed.
Example first_pass_does_not_duplicate_resources :
  length(h(freeze abstract_entry))=1 /\ length(eta(freeze abstract_entry))=1 /\ length(hopt(freeze abstract_entry))=1.
Proof. repeat split; reflexivity. Qed.
Definition entry_call_post := Snapshot true [NLAtom 1 [Sym 4;Lit 1]] [Storage(Cell(Lit 1) 0 (Some(Sym 5)))] [] [(3,Lit 1)]
  (sprop_relation successor [Sym 5;Sym 4]::old_guards).
Definition entry_after_call := Snapshot true [] [Storage(Cell(Lit 1) 0 (Some(Sym 4)))] [] [(3,Lit 1)]
  (sprop_relation successor [Sym 5;Sym 4]::old_guards).
Definition entry_emp_vc := HVC 0 (freeze abstract_entry) (fun _ w=>holds_in emp w).
Definition entry_nl_vc := HVC 0 (freeze abstract_entry) (hybrid_goal no_pred parameter_nl (WithNL(NLAtom 0 [Lit 1]) QEmp)).
Definition entry_return_vc := HVC 0 entry_call_post (cell_goal no_pred(Cell(Lit 1) 0 None)).
Definition entry_read_vc := HVC 0 entry_after_call (read_access(Lit 1) 0).
Definition entry_cell_vc := HVC 0 entry_after_call (cell_goal no_pred(Cell(Lit 1) 0 (Some(Sym 4)))).
Definition entry_formula_vc := HVC 0 entry_after_call (assertion_goal no_pred(QExists(QAtom(QData(QFree(Lit 1)) 0 (Some(QBound 0)))))).
Definition entry_inv_vc := HVC 0 entry_after_call (hybrid_goal no_pred parameter_nl storage_invariant).
Definition guarded_body_log := [entry_cell_vc;entry_cell_vc;entry_formula_vc;entry_inv_vc;entry_read_vc;
  entry_return_vc;entry_return_vc;entry_emp_vc;entry_emp_vc;entry_nl_vc].
Example complete_body_attempt :
  check_guarded_body no_pred parameter_nl (fun _ _=>false) no_solver empty_write_updater empty_call_updater hybrid_bit_specs
    0 (fun _=>false) current_cell_plan loop_base storage_invariant loop_guard one_iteration 0 []=(true,guarded_body_log).
Proof. reflexivity. Qed.
Lemma entry_cell_valid : vc_valid no_pred parameter_nl entry_cell_vc.
Proof.
  intros rho w Model; exact (@snapshot_resource_holds no_pred parameter_nl rho entry_after_call w
    (Storage(Cell(Lit 1) 0 (Some(Sym 4)))) Model ltac:(left; left; reflexivity)).
Qed.
Lemma entry_formula_valid : vc_valid no_pred parameter_nl entry_formula_vc.
Proof.
  intros rho w Model; destruct (entry_cell_valid rho w Model) as [p [Sub Stored]].
  exists p; split; [exact Sub|exists (rho 4); exact Stored].
Qed.
Lemma entry_inv_valid : vc_valid no_pred parameter_nl entry_inv_vc.
Proof.
  intros rho w Model; pose proof (entry_cell_valid rho w Model) as [p [Sub Stored]].
  pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Sym 4))) (entry_cell_valid rho w Model)) as [Own [Nonzero Value]].
  exists p; split; [exact Sub|]. split.
  - split; [exact Own|]. split; [exact Nonzero|exists (rho 4); exact Value].
  - exists (rho 4); exact Stored.
Qed.
Lemma guarded_body_log_valid : log_valid no_pred parameter_nl guarded_body_log.
Proof.
  constructor; [exact entry_cell_valid|]. constructor; [exact entry_cell_valid|].
  constructor; [exact entry_formula_valid|]. constructor; [exact entry_inv_valid|]. constructor.
  - intros rho w Model.
    pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Sym 4))) (entry_cell_valid rho w Model)) as [Own [N Value]].
    split; [exact Own|]. split; [exact N|exists (rho 4); exact Value].
  - assert (vc_valid no_pred parameter_nl entry_return_vc) as Return.
    { intros rho w Model.
      pose proof (@snapshot_resource_holds no_pred parameter_nl rho entry_call_post w (Storage(Cell(Lit 1) 0 (Some(Sym 5)))) Model
        ltac:(left; left; reflexivity)) as [p [Sub Stored]].
      exists p; split; [exact Sub|apply initialized_implies_permission with (v:=rho 5); exact Stored]. }
    constructor; [exact Return|]. constructor; [exact Return|].
    constructor; [intros rho w M; exists (fun _=>False); split; intros a F; contradiction|].
    constructor; [intros rho w M; exists (fun _=>False); split; intros a F; contradiction|].
    constructor; [|constructor]. intros rho w Model.
    pose proof (@snapshot_resource_holds no_pred parameter_nl rho (freeze abstract_entry) w (Storage(Cell(Lit 1) 0 (Some(Sym 2)))) Model
      ltac:(left; left; reflexivity)) as H.
    pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Sym 2))) H) as [Own [N Value]].
    exists (fun _=>False); split; [intros a F; contradiction|]. split.
    + split; [exact Own|]. split; [exact N|exists (rho 2); exact Value].
    + intros a F; contradiction.
Qed.
Lemma base_model rho w : wenv w 3=Some 1 -> models no_pred parameter_nl rho loop_base w.
Proof.
  intro Env; split; [exists (fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [constructor; [exact Env|constructor]|]. split; constructor.
Qed.

(* The SAME checked body attempt works at EVERY invariant cutpoint, not just
   at the initial x=7. Its abstract symbols are reinterpreted for each world. *)
Theorem any_enabled_cutpoint_is_safe w rho value pc :
  wenv w 3=Some 1 -> subperm pc (wperm w) -> hybrid_meaning no_pred parameter_nl rho w storage_invariant pc ->
  cevaluates rho w loop_guard value -> value<>0 ->
  program_safe hybrid_bit_impl rho w one_iteration /\ forall after,
    program_runs hybrid_bit_impl rho w one_iteration after ->
    (exists value, cevaluates rho after loop_guard value) /\
    exists pc, subperm pc (wperm after) /\ hybrid_meaning no_pred parameter_nl rho after storage_invariant pc.
Proof.
  intros Env Sub Inv Guard Nonzero.
  eapply (@guarded_body_sound no_pred parameter_nl hybrid_bit_impl rho (fun _ _=>false) no_solver
    empty_write_updater empty_call_updater hybrid_bit_specs 0 (fun _=>false) current_cell_plan loop_base w storage_invariant loop_guard
    one_iteration value 0 (fun _=>False) pc [] guarded_body_log).
  - exact hybrid_bit_interfaces.
  - apply base_model,Env.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exact Inv.
  - exact Sub.
  - intros a H F; contradiction.
  - exact Guard.
  - exact Nonzero.
  - exact complete_body_attempt.
  - exact guarded_body_log_valid.
Qed.
