From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
  PredicatePrecision StorageConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS WriteBounds AssignmentCPS ReturnCall CallBounds
  TemplateCall SourceCall ProgramExec DeclarationCPS ScopeExitCPS FiniteExecution StructuredProgram LoopPrefixes
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples NestedLoopExamples MixedAssertions MixedMatching MixedContractKinds MixedProgram MixedLoopExamples
  MixedTree MixedTreeSoundness MixedDiscarding MixedVerify ObjectAllocation AllocationExamples FiniteMixedCalls AllocatingProgram AllocatorProgramExamples
  AllocatingTree AllocatingVerify.
Import ListNotations.
Set Implicit Arguments.

Lemma node_contract_any_nl nl fn :
  finite_mixed_contract no_pred nl node_implementation fn(fun _ _ _=>False)(HPhi QEmp)node_post(Some[0;1]).
Proof. exact(concrete_allocator_has_finite_contract fn). Qed.
Lemma loop_allocator_interfaces : allocating_tree_interfaces no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater node_specs node_allocations node_implementation.
Proof.
  constructor.
  - constructor.
    + exact no_solver_sound.
    + apply conservative_policy_sound.
    + intros id args; apply emp_local.
    + apply empty_write_updater_sound.
    + exact empty_write_updater_scoped.
    + apply empty_call_updater_sound.
    + exact empty_call_updater_scoped.
    + apply node_contract_any_nl.
    + intros fn s args n Bs Ba x H; contradiction.
    + intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
    + exact node_calls_preserve_finiteness.
  - exact node_calls_preserve_finiteness.
  - apply empty_declaration_updater_sound.
  - exact empty_declaration_updater_scoped.
  - apply empty_leave_updater_sound.
  - exact empty_leave_updater_scoped.
Qed.
Definition allocation_loop_body := MProgram(PSeq(PCall 60 0[]3 0)
  (PAssign 61(LocalLvalue 3)(CAtom(EValue(Lit 0)))0)).
Definition allocation_loop_program := MSequence(MWhile 70 nested_storage_invariant loop_guard allocation_loop_body)
  (MProgram(PAssign 71(LocalLvalue 3)(CAtom(EValue(Lit 9)))0)).
Definition allocation_function value := MixedSourceFunction nested_storage_invariant
  (HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit value))))))allocation_loop_program(fun _=>false)(fun _ _ _=>PlanAtom).
Definition allocation_config := mixed_discarding_configuration nested_cell_plan.
Definition allocation_function_attempt := allocating_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater node_specs node_allocations 0 allocation_config
  loop_base(allocation_function 9)0[].
Definition allocation_function_log := Eval cbv in snd allocation_function_attempt.
Example allocation_function_log_length : length allocation_function_log=20.
Proof. reflexivity. Qed.
Example allocation_function_computes : allocation_function_attempt=(true,allocation_function_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque allocating_verify_function_raw exec_allocating_tree exec_allocating_program.
Lemma actual_allocator_preserves_bindings : calls_preserve_environment node_implementation.
Proof. intros fn args before value after Actual; inversion Actual; reflexivity. Qed.
Lemma allocation_loop_resources_derived :
  mixed_tree_resources no_pred parameter_nl node_specs node_implementation no_solver allocation_config allocation_loop_program.
Proof.
  apply mixed_discarding_resources; [exact nested_cell_plan_scoped|exact actual_allocator_preserves_bindings|].
  cbn; repeat split; reflexivity.
Qed.
Lemma allocation_final_vc loc s : In(Storage(Cell(Lit 1)0(Some(Lit 9))))(h s) ->
  vc_valid no_pred parameter_nl(HVC loc s(mixed_goal no_pred parameter_nl(mixed_source_ensure(allocation_function 9)))).
Proof.
  intros Member rho w Model.
  exact(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some(Lit 9))))Model(or_introl Member)).
Qed.
Lemma permission_at_any_position rho s w : snapshot_models no_pred parameter_nl rho s w ->
  (exists v,In(Storage(Cell(Lit 1)0(Some v)))(h s)) ->cell_goal no_pred(Cell(Lit 1)0 None)rho w.
Proof.
  intros M[v Member]; destruct(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))M(or_introl Member))as[p[Sub C]].
  exists p; split; [exact Sub|]. eapply initialized_implies_permission; exact C.
Qed.
Lemma allocation_loop_checks_valid : log_valid no_pred parameter_nl allocation_function_log.
Proof.
  repeat(constructor; [first[solve[ordinary_vc]|solve[mixed_current_vc]|
    solve[lazymatch goal with |-vc_valid _ _(HVC ?loc ?s _)=>exact(allocation_final_vc loc s(or_introl eq_refl))end]|
    solve[intros rho w Model; eapply permission_at_any_position; [exact Model|eexists; cbn; repeat(first[left; reflexivity|right])]]|
    solve[intros rho w Model; exists(fun _=>False); split; intros a F; contradiction]|
    solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Lemma allocation_function_vars_empty value : mixed_source_function_vars node_specs(allocation_function value)=[].
Proof. reflexivity. Qed.
Local Opaque allocation_loop_program allocation_config.
Theorem allocating_loop_function_correct : mixed_source_function_correct no_pred parameter_nl node_implementation
  (fun _=>0)caller_world(allocation_function 9).
Proof.
  eapply(@allocating_verify_function_raw_sound no_pred parameter_nl node_specs node_allocations node_implementation(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 allocation_config
    loop_base(allocation_function 9)0[]allocation_function_log caller_world(fun _=>False)(fun a=>a=1)).
  - exact loop_allocator_interfaces.
  - exact allocation_loop_resources_derived.
  - apply base_model; reflexivity.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - rewrite allocation_function_vars_empty; intros z H; contradiction.
  - exact ScopedExamples.caller_finite.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exists(fun _=>False),(fun a=>a=1); split; [intros a F; contradiction|].
    split; [intro a; tauto|]. split.
    + split; [split; [reflexivity|]; split; [discriminate|exists 7; reflexivity]|intros a F; contradiction].
    + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a Eq; exact Eq.
  - intros a Own F; contradiction.
  - exact allocation_function_computes.
  - exact allocation_loop_checks_valid.
Qed.
Local Transparent allocation_loop_program.
Definition allocated_middle := object_world caller_world 3[0;1].
Definition returned_middle := written_world allocated_middle 1 0 3.
Definition allocating_loop_exit := written_world returned_middle 1 0 0.
Definition allocating_final := written_world allocating_loop_exit 1 0 9.
Lemma allocating_body_really_runs : mixed_tree_runs node_implementation(fun _=>0)caller_world allocation_loop_body allocating_loop_exit.
Proof.
  constructor; eapply PR_seq with(w1:=returned_middle).
  - eapply PR_call with(values:=[])(address:=1)(result:=3)(middle:=allocated_middle).
    + constructor.
    + reflexivity.
    + apply example_allocates; lia.
    + econstructor; [left; reflexivity|lia|reflexivity].
  - constructor; exists 1,0; split; [constructor; reflexivity|]. split; [constructor; constructor|].
    econstructor; [left; reflexivity|lia|reflexivity].
Qed.
Theorem allocating_function_really_terminates :
  mixed_tree_runs node_implementation(fun _=>0)caller_world allocation_loop_program allocating_final.
Proof.
  eapply MR_sequence with(middle:=allocating_loop_exit).
  - eapply MR_while_true with(v:=7)(middle:=allocating_loop_exit).
    + exact initial_guard.
    + discriminate.
    + exact allocating_body_really_runs.
    + apply MR_while_false; constructor; econstructor; [reflexivity|left; reflexivity|lia|reflexivity].
  - constructor; constructor; exists 1,9; split; [constructor; reflexivity|]. split; [constructor; constructor|].
    econstructor; [left; reflexivity|lia|reflexivity].
Qed.
Example allocating_actual_post_state : wmem allocating_final 1=Some(0,Some 9) /\
  wmem allocating_final 3=Some(0,None) /\wmem allocating_final 4=Some(1,None).
Proof. repeat split; reflexivity. Qed.
Local Transparent allocating_verify_function_raw exec_allocating_tree exec_allocating_program.
Definition wrong_allocation_attempt := allocating_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater node_specs node_allocations 0 allocation_config
  loop_base(allocation_function 10)0[].
Definition wrong_allocation_log := Eval cbv in snd wrong_allocation_attempt.
Example wrong_allocation_still_generates_checks : wrong_allocation_attempt=(true,wrong_allocation_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque allocating_verify_function_raw exec_allocating_tree exec_allocating_program.
Theorem wrong_allocating_postcondition_rejected : ~log_valid no_pred parameter_nl wrong_allocation_log.
Proof.
  intro Valid.
  assert(mixed_source_function_correct no_pred parameter_nl node_implementation(fun _=>0)caller_world(allocation_function 10))as Correct.
  {
  eapply(@allocating_verify_function_raw_sound no_pred parameter_nl node_specs node_allocations node_implementation(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 allocation_config
    loop_base(allocation_function 10)0[]wrong_allocation_log caller_world(fun _=>False)(fun a=>a=1)).
  - exact loop_allocator_interfaces.
  - exact allocation_loop_resources_derived.
  - apply base_model; reflexivity.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - rewrite allocation_function_vars_empty; intros z H; contradiction.
  - exact ScopedExamples.caller_finite.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exists(fun _=>False),(fun a=>a=1); split; [intros a F; contradiction|].
    split; [intro a; tauto|]. split.
    + split; [split; [reflexivity|]; split; [discriminate|exists 7; reflexivity]|intros a F; contradiction].
    + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a Eq; exact Eq.
  - intros a Own F; contradiction.
  - exact wrong_allocation_still_generates_checks.
  - exact Valid. }
  destruct Correct as[Safe All].
  destruct(All allocating_final allocating_function_really_terminates)as[Fin[pc[Sub Post]]].
  destruct Post as[Nonzero[Value Footprint]]; discriminate Value.
Qed.
