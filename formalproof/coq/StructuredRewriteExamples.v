From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume Consolidate QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridWellFormed DeclarationCPS ScopeExitCPS ScopedSoundness ResourceRewrite
  StructuredProgram StructuredEffects StructuredAnalysis StructuredComposition DiscardingLoops FunctionVerify
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples NestedLoopExamples StructuredCompositionExamples FunctionVerifyExamples NestedFunctionVerify.
Import ListNotations.

Definition retain_rewrite_updater : rewrite_updater := fun _ _ _ _ _ after=>eta(freeze after).
Lemma retain_rewrite_updater_scoped : rewrite_updater_scoped retain_rewrite_updater.
Proof.
  intros code loc before lhs rhs after n B L R A x H; apply A.
  unfold snapshot_vars; repeat rewrite in_app_iff; right; right; right; right; exact H.
Qed.
Definition harmless_rewrite := SRewrite 50 QEmp QEmp choose_atom retain_rewrite_updater.
(* Insert the annotation inside the existing loops and nested scopes, before
   each executable leaf. Its concrete meaning is a no-op; symbolic checking
   still performs consume/produce and validates both new and final VCs. *)
Fixpoint annotated p := match p with
  | SProgram p=>SSequence harmless_rewrite(SProgram p)
  | SSequence a b=>SSequence(annotated a)(annotated b)
  | SConditional g a b=>SConditional g(annotated a)(annotated b)
  | SLocal loc x T body=>SLocal loc x T(annotated body)
  | SWhile loc inv g body=>SWhile loc inv g(annotated body)
  | SRewrite loc lhs rhs select upd=>SRewrite loc lhs rhs select upd end.
Lemma annotated_runs impl rho w p after : structured_runs impl rho w p after ->structured_runs impl rho w(annotated p)after.
Proof.
  intro Run; induction Run; cbn[annotated].
  - eapply SR_sequence; [apply SR_rewrite|apply SR_program; exact H].
  - eapply SR_sequence; eassumption.
  - eapply SR_true; eassumption.
  - eapply SR_false; eassumption.
  - eapply SR_local; eassumption.
  - apply SR_while_false,H.
  - eapply SR_while_true; eassumption.
  - apply SR_rewrite.
Qed.
Definition annotated_body_at loc := annotated(nested_body_at loc).
Definition annotated_config := discarding_configuration no_solver current_cell_plan annotated_body_at.
Definition annotated_function := SourceFunction(source_require nested_function)(source_ensure nested_function)
  (annotated nested_program)(fun _=>false)choose_atom.
Lemma annotated_source_is_discarding : discarding_source annotated_body_at(annotated nested_program).
Proof.
  cbn[discarding_source annotated annotated_body_at nested_body_at nested_program outer_loop outer_body inner_loop inner_body
    lift_lexical scoped_iteration nested_locals harmless_rewrite].
  repeat split; try reflexivity; try exact choose_atom_scoped; try exact retain_rewrite_updater_scoped;
    try(eexists _,_; reflexivity).
Qed.
Lemma annotated_resources : structured_resources no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl no_solver annotated_config
  (source_body annotated_function).
Proof. apply discarding_source_resources; [exact current_cell_plan_scoped|exact annotated_source_is_discarding]. Qed.
Definition annotated_attempt := verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 annotated_config
  loop_base annotated_function 0[].
Definition annotated_log := Eval cbv in snd annotated_attempt.
Lemma actual_annotated_verification : annotated_attempt=(true,annotated_log).
Proof. vm_compute; reflexivity. Qed.

Ltac rewrite_vc := intros rho w Model;
  let Consolidated:=fresh "Consolidated" in
  lazymatch type of Model with snapshot_models _ _ _ ?snap _ =>
    pose proof(@consolidate_sound no_pred parameter_nl rho(State snap[])w Model)as Consolidated end;
  first[solve[exists rho; split; [intros x H; reflexivity|first[exact Model|exact Consolidated]]]
  |solve[pose proof Model as [[po[Sub Heap]]Rest]; exists po,(fun _=>False);
      split; [first[exact Model|exact Consolidated]|]; split; [exact Heap|]; split; [exact Sub|];
      split; [intros a F; contradiction|]; split; intros a F; contradiction]].
Lemma annotated_log_valid : log_valid no_pred parameter_nl annotated_log.
Proof.
  repeat(constructor; [first[solve[ordinary_vc]|solve[current_formula]|solve[fixed_formula]|solve[rewrite_vc]|
    solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.

Qed.
Local Opaque verify_function_raw exec_structured.
Theorem annotated_function_contract_is_proved : source_function_correct no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl
  (fun _=>0)caller_world annotated_function.
Proof.
  eapply(@verify_function_raw_sound no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 annotated_config loop_base annotated_function 0[]annotated_log
    caller_world(fun _=>False)(fun a=>a=1)).
  - exact checked_interfaces.
  - exact annotated_resources.
  - apply base_model; reflexivity.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - split.
    + split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
    + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a Eq; exact Eq.
  - intros a Own F; contradiction.
  - exact actual_annotated_verification.
  - exact annotated_log_valid.
Qed.
Theorem annotated_function_covers_arbitrary_iterations inner_count outer_count :
  structured_safe hybrid_bit_impl(fun _=>0)caller_world(annotated nested_program) /\
  exists pc,subperm pc(wperm(written_world(nested_exit inner_count outer_count)1 0 42)) /\
    hybrid_meaning no_pred parameter_nl(fun _=>0)(written_world(nested_exit inner_count outer_count)1 0 42)(source_ensure annotated_function)pc.
Proof.
  destruct annotated_function_contract_is_proved as[[Safe Ready]All]; split; [exact Safe|].
  exact(proj2(All _ (annotated_runs hybrid_bit_impl(fun _=>0)caller_world nested_program _ (complete_nested_execution inner_count outer_count)))).
Qed.

Definition wrong_annotated_function := SourceFunction(source_require nested_function)
  (WithNL(NLAtom 0[Lit 1])(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 43))))))
  (annotated nested_program)(fun _=>false)choose_atom.
Lemma wrong_annotated_contract_is_false :
  ~source_function_correct no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)caller_world wrong_annotated_function.
Proof.
  intros[Safe All].
  destruct(All _ (annotated_runs hybrid_bit_impl(fun _=>0)caller_world nested_program _ (complete_nested_execution 0 0)))
    as[Finite[pc[Sub[NL[Nz[Value Footprint]]]]]].
  discriminate Value.
Qed.
Theorem reliable_checker_rejects_wrong_annotated_function checker : checker_sound no_pred parameter_nl checker ->
  verify_function no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater empty_declaration_updater
    empty_leave_updater hybrid_bit_specs 0 annotated_config loop_base wrong_annotated_function 0 checker=false.
Proof.
  intro Checker; destruct(verify_function no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
    empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 annotated_config loop_base wrong_annotated_function 0 checker)eqn:Accepted;
    [|reflexivity]. exfalso; apply wrong_annotated_contract_is_false.
  eapply(@verify_function_sound no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 annotated_config loop_base wrong_annotated_function 0 checker
    caller_world(fun _=>False)(fun a=>a=1)).
  - exact checked_interfaces.
  - exact Checker.
  - exact annotated_resources.
  - apply base_model; reflexivity.
  - split; [constructor|reflexivity].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - split.
    + split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
    + exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a Eq; exact Eq.
  - intros a Own F; contradiction.
  - exact Accepted.
Qed.
Lemma annotated_log_length : length annotated_log=54.
Proof. reflexivity. Qed.
