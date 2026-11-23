From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl
  ResourceProduction MemoryFrame WriteCPS ReturnCall SourceCall ProgramExec HybridContracts HybridProgram LoopBackedge
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples.
Import ListNotations.
Definition current_cell_plan : plan_selector := fun s _ _=>
  PlanWitness (QFree(match h(freeze s) with Storage(Cell _ _ (Some v))::_=>v | _=>Lit 0 end)) PlanAtom.
Definition storage_invariant := WithNL (NLAtom 0 [Lit 1]) (QExists(QAtom(QData(QFree(Lit 1)) 0 (Some(QBound 0))))).
Definition one_iteration := PCall 10 40 [CAtom(EValue(Lit 1))] 3 0.
Definition loop_guard := CAtom(ELocal 3 0).
Definition iteration_log := [hybrid_bit_return_vc;hybrid_bit_return_vc;hybrid_bit_pre_vc;hybrid_bit_pre_vc;hybrid_bit_nl_vc].
Definition invariant_cell_vc := HVC 0 (freeze hybrid_bit_after_return) (cell_goal no_pred (Cell(Lit 1) 0 (Some(Sym 0)))).
Definition invariant_formula_vc := HVC 0 (freeze hybrid_bit_after_return)
  (assertion_goal no_pred (QExists(QAtom(QData(QFree(Lit 1)) 0 (Some(QBound 0)))))).
Definition invariant_nl_vc := HVC 0 (freeze hybrid_bit_after_return) (hybrid_goal no_pred parameter_nl storage_invariant).
Definition backedge_log := [invariant_cell_vc;invariant_cell_vc;invariant_formula_vc;invariant_nl_vc;hybrid_bit_read_vc]++iteration_log.
Example checked_iteration_uses_current_store :
  check_loop_body no_pred parameter_nl (fun _ _=>false) no_solver empty_write_updater empty_call_updater
    hybrid_bit_specs 0 (fun _=>false) current_cell_plan hybrid_caller_state storage_invariant loop_guard one_iteration 0 []=
      (true,backedge_log).
Proof. reflexivity. Qed.
Example invariant_witness_is_the_return_not_the_old_value :
  current_cell_plan hybrid_bit_after_return [] 3=PlanWitness(QFree(Sym 0)) PlanAtom.
Proof. reflexivity. Qed.
Lemma invariant_cell_valid : vc_valid no_pred parameter_nl invariant_cell_vc.
Proof.
  intros rho w Model; exact (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_bit_after_return) w
    (Storage(Cell(Lit 1) 0 (Some(Sym 0)))) Model ltac:(left; left; reflexivity)).
Qed.
Lemma invariant_formula_valid : vc_valid no_pred parameter_nl invariant_formula_vc.
Proof.
  intros rho w Model.
  destruct (invariant_cell_valid rho w Model) as [p [Sub Stored]].
  exists p; split; [exact Sub|]. exists (rho 0); exact Stored.
Qed.
Lemma invariant_nl_valid : vc_valid no_pred parameter_nl invariant_nl_vc.
Proof.
  intros rho w Model; pose proof (invariant_cell_valid rho w Model) as [p [Sub Stored]].
  pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Sym 0))) (invariant_cell_valid rho w Model))
    as [Owned [Nonzero Value]].
  exists p; split; [exact Sub|]. split.
  - split; [exact Owned|]. split; [exact Nonzero|exists (rho 0); exact Value].
  - exists (rho 0); exact Stored.
Qed.
Lemma backedge_log_valid : log_valid no_pred parameter_nl backedge_log.
Proof.
  constructor; [exact invariant_cell_valid|]. constructor; [exact invariant_cell_valid|].
  constructor; [exact invariant_formula_valid|]. constructor; [exact invariant_nl_valid|].
  eapply valid_sublog; [|exact hybrid_bit_log_valid].
  intros v H; cbn in H |- *; tauto.
Qed.
Theorem actual_iteration_preserves_the_invariant :
  program_safe hybrid_bit_impl (fun _=>0) caller_world one_iteration /\
  forall after, program_runs hybrid_bit_impl (fun _=>0) caller_world one_iteration after ->
    (exists value, cevaluates (fun _=>0) after loop_guard value) /\
    exists pc, subperm pc (wperm after) /\ hybrid_meaning no_pred parameter_nl (fun _=>0) after storage_invariant pc.
Proof.
  eapply (@checked_body_preserves_invariant no_pred parameter_nl hybrid_bit_impl (fun _=>0)
    (fun _ _=>false) no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0
    (fun _=>false) current_cell_plan hybrid_caller_state caller_world storage_invariant loop_guard one_iteration 0 [] backedge_log).
  - exact hybrid_bit_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact checked_iteration_uses_current_store.
  - exact backedge_log_valid.
Qed.
Lemma iteration_zero : program_runs hybrid_bit_impl (fun _=>0) caller_world one_iteration hybrid_bit_zero_world.
Proof.
  eapply PR_call with (values:=[1]) (address:=1) (result:=0) (middle:=written_world caller_world 1 0 1).
  - constructor; [constructor; constructor|constructor].
  - reflexivity.
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [left; reflexivity|].
    econstructor; [reflexivity|discriminate|reflexivity].
  - econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Lemma iteration_one : program_runs hybrid_bit_impl (fun _=>0) caller_world one_iteration hybrid_bit_one_world.
Proof.
  eapply PR_call with (values:=[1]) (address:=1) (result:=1) (middle:=written_world caller_world 1 0 2).
  - constructor; [constructor; constructor|constructor].
  - reflexivity.
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
    econstructor; [reflexivity|discriminate|reflexivity].
  - econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Theorem both_backedges_have_concrete_invariant_models :
  (exists pc, subperm pc (wperm hybrid_bit_zero_world) /\ hybrid_meaning no_pred parameter_nl (fun _=>0) hybrid_bit_zero_world storage_invariant pc) /\
  (exists pc, subperm pc (wperm hybrid_bit_one_world) /\ hybrid_meaning no_pred parameter_nl (fun _=>0) hybrid_bit_one_world storage_invariant pc).
Proof.
  split; [exact (proj2 (proj2 actual_iteration_preserves_the_invariant _ iteration_zero))|
    exact (proj2 (proj2 actual_iteration_preserves_the_invariant _ iteration_one))].
Qed.
Example guard_checks_do_not_import_the_read_cache :
  freeze(checks_only hybrid_bit_after_return hybrid_bit_after_read)=freeze hybrid_bit_after_return /\
  hopt(freeze(checks_only hybrid_bit_after_return hybrid_bit_after_read))=[].
Proof. split; reflexivity. Qed.
Definition null_guard := CAtom(ERead(EValue(Lit 0)) 0).
Definition null_backedge := check_backedge no_pred parameter_nl (fun _ _=>false) no_solver (fun _=>false)
  current_cell_plan hybrid_caller_state storage_invariant null_guard 0 [].
Definition null_guard_vc := HVC 0 (freeze hybrid_caller_state) (read_access(Lit 0) 0).
Example null_guard_does_not_remove_its_check : In null_guard_vc (snd null_backedge).
Proof. vm_compute; repeat (first [left; reflexivity|right]). Qed.
Theorem invalid_next_guard_prevents_backedge_acceptance : ~log_valid no_pred parameter_nl (snd null_backedge).
Proof.
  intro Valid; apply Forall_forall with (x:=null_guard_vc) in Valid; [|exact null_guard_does_not_remove_its_check].
  destruct (Valid (fun _=>0) caller_world hybrid_caller_model) as [Own [Nonzero Rest]]; apply Nonzero; reflexivity.
Qed.

Definition stale_plan : plan_selector := fun _ _ _=>PlanWitness(QFree(Lit 7)) PlanAtom.
Definition stale_backedge := check_loop_body no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 (fun _=>false) stale_plan hybrid_caller_state
  storage_invariant loop_guard one_iteration 0 [].
Definition stale_cell_vc := HVC 0 (freeze hybrid_bit_after_return) (cell_goal no_pred(Cell(Lit 1) 0 (Some(Lit 7)))).
Example stale_witness_still_has_its_own_obligation : In stale_cell_vc (snd stale_backedge).
Proof. vm_compute; repeat (first [left; reflexivity|right]). Qed.
Lemma body_final_state_has_a_model : snapshot_models no_pred parameter_nl bad_valuation
  (freeze hybrid_bit_after_return) hybrid_bit_one_world.
Proof.
  destruct reachable_true_branch_model as [H [O [G [P N]]]].
  split; [exact H|]. split; [constructor|]. split; [exact G|]. split; [|constructor].
  inversion P as [|? ? First Rest]; subst; inversion Rest as [|? ? Second Last]; subst; exact Last.
Qed.
Theorem old_entry_witness_is_rejected_after_mutation : ~log_valid no_pred parameter_nl (snd stale_backedge).
Proof.
  intro Valid; apply Forall_forall with (x:=stale_cell_vc) in Valid; [|exact stale_witness_still_has_its_own_obligation].
  destruct (Valid bad_valuation hybrid_bit_one_world body_final_state_has_a_model) as [p [Sub [N [Value Foot]]]].
  cbn in Value; discriminate.
Qed.
