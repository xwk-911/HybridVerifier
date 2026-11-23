From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram DeclarationCPS ScopeExitCPS StructuredProgram
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples NestedLoopExamples
  MixedAssertions MixedMatching MixedProgram MixedProgramExamples MixedLoopExamples MixedTree MixedTreeSoundness MixedDiscarding MixedVerify.
Import ListNotations.

Definition separated_hybrid f := match f with
  | Formal phi=>HPhi phi
  | WithNL atom phi=>HSep(HNL(nl_id atom)(map QFree(nl_args atom))QEmp)(HPhi phi) end.
Fixpoint full_mixed_tree p := match p with
  | SProgram p=>MProgram p
  | SSequence a b=>MSequence(full_mixed_tree a)(full_mixed_tree b)
  | SConditional g a b=>MConditional g(full_mixed_tree a)(full_mixed_tree b)
  | SLocal loc x T body=>MLocal loc x T(full_mixed_tree body)
  | SWhile loc inv g body=>MWhile loc(separated_hybrid inv)g(full_mixed_tree body)
  | SRewrite loc lhs rhs select upd=>MRewrite loc lhs rhs select upd end.
Lemma full_tree_preserves_actual_runs impl rho before p after : structured_runs impl rho before p after ->
  mixed_tree_runs impl rho before(full_mixed_tree p)after.
Proof.
  intro Run; induction Run; cbn;
    [constructor|eapply MR_sequence|eapply MR_true|eapply MR_false|eapply MR_local|eapply MR_while_false|eapply MR_while_true|constructor]; eassumption.
Qed.
Definition full_config := mixed_discarding_configuration nested_cell_plan.
Definition full_program := full_mixed_tree nested_program.
Definition full_function := MixedSourceFunction nested_storage_invariant
  (HSep(HNL 0[QFree(Lit 1)]QEmp)(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 42)))))))
  full_program(fun _=>false)choose_pair.
Definition full_function_attempt := mixed_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater mixed_bit_specs 0 full_config
  loop_base full_function 0[].
Definition full_function_log := Eval cbv in snd full_function_attempt.
Example actual_full_function_verification : full_function_attempt=(true,full_function_log).
Proof. vm_compute; reflexivity. Qed.
Lemma full_function_log_length : length full_function_log=31.
Proof. reflexivity. Qed.
Lemma full_function_interfaces : mixed_tree_interfaces no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater mixed_bit_specs hybrid_bit_impl.
Proof.
  constructor; [exact mixed_bit_interfaces|exact bit_calls_are_finite|apply empty_declaration_updater_sound|
    exact empty_declaration_updater_scoped|apply empty_leave_updater_sound|exact empty_leave_updater_scoped].
Qed.
Lemma full_source_is_discarding : mixed_discarding_source full_program.
Proof. cbn; repeat split; reflexivity. Qed.
Lemma full_resources_are_derived : mixed_tree_resources no_pred parameter_nl mixed_bit_specs hybrid_bit_impl no_solver full_config full_program.
Proof. apply mixed_discarding_resources; [exact nested_cell_plan_scoped|exact bit_calls_preserve_environment|exact full_source_is_discarding]. Qed.
Lemma first_mixed_fixed loc s : In(Storage(Cell(Lit 1)0(Some(Lit 42))))(h s) ->
  vc_valid no_pred parameter_nl(HVC loc s(mixed_goal no_pred parameter_nl(mixed_source_ensure full_function))).
Proof.
  intros Member rho w Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some(Lit 42))))Model(or_introl Member))as[p[Sub Stored]].
  exists p; split; [exact Sub|]. exists(fun _=>False),p; split; [intros a F; contradiction|].
  split; [intro a; tauto|]. split; [|exact Stored].
  split; [exact(@first_cell_read rho s w(Lit 1)0(Lit 42)Model Member)|intros a F; contradiction].
Qed.
Ltac mixed_fixed_vc := lazymatch goal with
  |- vc_valid _ _ (HVC ?loc ?s _) =>exact(first_mixed_fixed loc s(or_introl eq_refl)) end.
Lemma full_function_log_valid : log_valid no_pred parameter_nl full_function_log.
Proof.
  repeat(constructor; [first[solve[ordinary_vc]|solve[mixed_current_vc]|solve[mixed_fixed_vc]|
    solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Local Opaque mixed_verify_function_raw exec_mixed_tree.
Theorem full_function_contract_is_proved : mixed_source_function_correct no_pred parameter_nl hybrid_bit_impl
  (fun _=>0)caller_world full_function.
Proof.
  eapply(@mixed_verify_function_raw_sound no_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 full_config loop_base full_function 0[]full_function_log
    caller_world(fun _=>False)(fun a=>a=1)).
  - exact full_function_interfaces.
  - exact full_resources_are_derived.
  - apply base_model; reflexivity.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exists(fun _=>False),(fun a=>a=1); split; [intros a F; contradiction|].
    split; [intro a; tauto|]. split.
    + split; [split; [reflexivity|]; split; [discriminate|exists 7; reflexivity]|intros a F; contradiction].
    + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a Eq; exact Eq.
  - intros a Own F; contradiction.
  - exact actual_full_function_verification.
  - exact full_function_log_valid.
Qed.
Theorem full_verify_covers_arbitrary_nested_iterations inner_count outer_count :
  mixed_tree_safe hybrid_bit_impl(fun _=>0)caller_world full_program /\
  exists pc,subperm pc(wperm(written_world(nested_exit inner_count outer_count)1 0 42)) /\
    mixed_meaning no_pred parameter_nl(fun _=>0)[](written_world(nested_exit inner_count outer_count)1 0 42)(mixed_source_ensure full_function)pc.
Proof.
  destruct full_function_contract_is_proved as[Safe All]; split; [exact Safe|].
  apply(proj2(All _ (@full_tree_preserves_actual_runs hybrid_bit_impl(fun _=>0)caller_world nested_program (written_world(nested_exit inner_count outer_count)1 0 42)(complete_nested_execution inner_count outer_count)))).
Qed.

(* Reject a wrong final contract using the function soundness theorem and an
   actual terminating nested execution, not a hand-selected symbolic branch. *)
Definition wrong_full_function := MixedSourceFunction nested_storage_invariant
  (HSep(HNL 0[QFree(Lit 1)]QEmp)(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 43)))))))
  full_program(fun _=>false)choose_pair.
Local Transparent mixed_verify_function_raw exec_mixed_tree.
Definition wrong_full_attempt := mixed_verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater mixed_bit_specs 0 full_config
  loop_base wrong_full_function 0[].
Definition wrong_full_log := Eval cbv in snd wrong_full_attempt.
Example wrong_contract_generates_a_complete_log : wrong_full_attempt=(true,wrong_full_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque mixed_verify_function_raw exec_mixed_tree.
Theorem wrong_nested_postcondition_is_rejected : ~log_valid no_pred parameter_nl wrong_full_log.
Proof.
  intro Valid.
  assert(mixed_source_function_correct no_pred parameter_nl hybrid_bit_impl(fun _=>0)caller_world wrong_full_function)as Correct.
  { eapply(@mixed_verify_function_raw_sound no_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
      empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 full_config loop_base wrong_full_function 0[]wrong_full_log
      caller_world(fun _=>False)(fun a=>a=1)).
    - exact full_function_interfaces.
    - exact full_resources_are_derived.
    - apply base_model; reflexivity.
    - split; [constructor|reflexivity].
    - intros z H; contradiction.
    - intros z H; contradiction.
    - exact caller_finite.
    - intros a F; contradiction.
    - intros a F; contradiction.
    - exists(fun _=>False),(fun a=>a=1); split; [intros a F; contradiction|].
      split; [intro a; tauto|]. split.
      + split; [split; [reflexivity|]; split; [discriminate|exists 7; reflexivity]|intros a F; contradiction].
      + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    - intros a Eq; exact Eq.
    - intros a Own F; contradiction.
    - exact wrong_contract_generates_a_complete_log.
    - exact Valid. }
  destruct Correct as[Safe All].
  destruct(All _ (@full_tree_preserves_actual_runs hybrid_bit_impl(fun _=>0)caller_world nested_program
    (written_world(nested_exit 0 0)1 0 42)(complete_nested_execution 0 0)))as[Fin[pc[Sub Post]]].
  destruct Post as[pa[pb[D[J[NL[Nonzero[Value Foot]]]]]]].
  discriminate Value.
Qed.
