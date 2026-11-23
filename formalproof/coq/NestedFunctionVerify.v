From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridWellFormed DeclarationCPS ScopeExitCPS ScopedSoundness StructuredProgram StructuredEffects StructuredComposition FunctionVerify
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples NestedLoopExamples StructuredCompositionExamples FunctionVerifyExamples.
Import ListNotations.
Definition nested_function := SourceFunction storage_invariant
  (WithNL(NLAtom 0[Lit 1])(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 42))))))
  nested_program(fun _=>false)choose_atom.
Definition nested_function_attempt := verify_function_raw no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 computed_nested_config
  loop_base nested_function 0[].
Definition nested_function_log := Eval cbv in snd nested_function_attempt.
Lemma actual_nested_function_verification : nested_function_attempt=(true,nested_function_log).
Proof. vm_compute; reflexivity. Qed.
Lemma nested_function_log_length : length nested_function_log=38.
Proof. reflexivity. Qed.
Lemma nested_function_log_valid : log_valid no_pred parameter_nl nested_function_log.
Proof.
  repeat(constructor; [first[solve[ordinary_vc]|solve[current_formula]|solve[fixed_formula]|
    solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Local Opaque verify_function_raw exec_structured.
Theorem nested_function_contract_is_proved : source_function_correct no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl
  (fun _=>0)caller_world nested_function.
Proof.
  eapply(@verify_function_raw_sound no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 computed_nested_config loop_base nested_function 0[]nested_function_log
    caller_world(fun _=>False)(fun a=>a=1)).
  - exact checked_interfaces.
  - exact nested_resources_are_derived.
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
  - exact actual_nested_function_verification.
  - exact nested_function_log_valid.
Qed.
Theorem nested_function_verify_covers_arbitrary_iterations inner_count outer_count :
  structured_safe hybrid_bit_impl(fun _=>0)caller_world nested_program /\
  exists pc,subperm pc(wperm(written_world(nested_exit inner_count outer_count)1 0 42)) /\
    hybrid_meaning no_pred parameter_nl(fun _=>0)(written_world(nested_exit inner_count outer_count)1 0 42)(source_ensure nested_function)pc.
Proof.
  destruct nested_function_contract_is_proved as[[Safe Ready]All]. split; [exact Safe|].
  exact(proj2(All _ (complete_nested_execution inner_count outer_count))).
Qed.
