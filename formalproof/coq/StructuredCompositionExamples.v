From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridEffects DeclarationCPS ScopeExitCPS ScopedProgram ScopedSoundness
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredEffects StructuredPrefixAnalysis
  StructuredComposition DiscardingLoops
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples NestedLoopExamples.
Import ListNotations.
Definition nested_body_at loc := if Nat.eq_dec loc 20 then inner_body else outer_body.
Definition computed_nested_config := discarding_configuration no_solver current_cell_plan nested_body_at.
Lemma nested_source_is_discarding : discarding_source nested_body_at nested_program.
Proof.
  cbn[discarding_source nested_program outer_loop outer_body inner_loop inner_body lift_lexical scoped_iteration nested_locals].
  repeat split; try reflexivity; eexists _,_; reflexivity.
Qed.
Lemma nested_resources_are_derived : structured_resources no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl no_solver
  computed_nested_config nested_program.
Proof. apply discarding_source_resources; [exact current_cell_plan_scoped|exact nested_source_is_discarding]. Qed.
Definition computed_nested_attempt := exec_structured no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 computed_nested_config
  hybrid_caller_state nested_program 0[](fun _=>pass_arm).
Lemma computed_nested_has_same_checked_log : computed_nested_attempt=(true,nested_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque exec_structured.
Theorem nested_execution_composition_is_sound : structured_ready_result no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl
  (fun _=>0)caller_world 0 nested_program(fun _=>pass_arm).
Proof.
  eapply(@exec_structured_composition nested_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 computed_nested_config
    hybrid_caller_state caller_world(fun _=>0)0[](fun _=>pass_arm)nested_log).
  - exact checked_interfaces.
  - exact nested_resources_are_derived.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intros next s log v H; exact H.
  - exact computed_nested_has_same_checked_log.
  - exact nested_log_valid.
Qed.
Theorem arbitrarily_many_nested_iterations_are_covered inner_count outer_count :
  structured_safe hybrid_bit_impl(fun _=>0)caller_world nested_program /\
  structured_calls_ready no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)caller_world nested_program /\
  program_post no_pred parameter_nl(fun _=>0)0(written_world(nested_exit inner_count outer_count)1 0 42)(fun _=>pass_arm).
Proof.
  destruct nested_execution_composition_is_sound as[[Safe Ready]All]; split; [exact Safe|]. split; [exact Ready|].
  apply All,complete_nested_execution.
Qed.

(* The changed configuration uses a computed havoc selection, but its source
   log is unchanged here: both mixed invariants discard both heaps. The old
   bad-tail check remains in that complete log and still prevents acceptance. *)
Local Transparent exec_structured.
Definition computed_bad_attempt := exec_structured no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 computed_nested_config
  hybrid_caller_state bad_nested_program 0[](fun _=>pass_arm).
Lemma computed_bad_log : computed_bad_attempt=(true,[bad_tail_vc;bad_tail_vc]++nested_before_tail).
Proof. vm_compute; reflexivity. Qed.
Local Opaque exec_structured computed_bad_attempt.
Theorem computed_bad_tail_rejected : ~log_valid no_pred parameter_nl(snd computed_bad_attempt).
Proof.
  rewrite computed_bad_log; intro Valid.
  pose proof(@Forall_inv hybrid_vc(vc_valid no_pred parameter_nl)bad_tail_vc(bad_tail_vc::nested_before_tail)Valid)as First.
  destruct(First(fun _=>0)hybrid_bit_zero_world zero_exit_model)as[p[Sub[Nonzero Rest]]]; apply Nonzero; reflexivity.
Qed.

Lemma tail_stores_42 rho before after :
  wenv before 3=Some 1 ->structured_runs hybrid_bit_impl rho before(SProgram tail_program)after ->
  wmem after 1=Some(0,Some 42).
Proof.
  intros Env Run; inversion Run; subst.
  match goal with P:program_runs _ _ _ _ _|-_=>inversion P; subst end.
  match goal with A:assignment_executes _ _ _ _ _ _|-_=>destruct A as[a[v[Addr[Value Write]]]]end.
  assert(a=1)as->by(inversion Addr; congruence).
  assert(v=42)as->.
  { eapply cevaluates_deterministic; [exact Value|constructor; constructor]. }
  inversion Write; reflexivity.
Qed.
Theorem every_nested_exit_has_the_final_value : forall after,
  structured_runs hybrid_bit_impl(fun _=>0)caller_world nested_program after ->wmem after 1=Some(0,Some 42).
Proof.
  intros after Run; inversion Run; subst.
  match goal with Prefix:structured_runs _ _ caller_world outer_loop ?middle|-_=>
    pose proof(@structured_environment hybrid_bit_impl(fun _=>0)caller_world outer_loop middle bit_calls_preserve_environment Prefix)as Env end.
  eapply tail_stores_42; [rewrite Env; reflexivity|eassumption].
Qed.
