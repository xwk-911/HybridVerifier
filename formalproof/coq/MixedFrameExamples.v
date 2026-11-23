From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport MemoryFrame WriteCPS ReturnCall AssignmentCPS ProgramExec StorageShape
  HybridEffects Havoc HavocExit DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes
  StructuredEffects StructuredFrames SourceExamples CallBoundaryExamples SourceCallExamples HybridContractsExamples StorageExamples PrecisionExample
  HybridTemplateExamples HybridProgramExamples FramedLoopExamples FootprintExamples StructuredEffectsExamples
  MixedAssertions MixedProgram MixedTree MixedProgramExamples MixedPreconditions MixedEffects MixedTreeEffects MixedTreeFrames.
Import ListNotations.
Set Implicit Arguments.

Definition mixed_scoped_frame_body := MSequence(MLocal 31 3 0(MLocal 32 3 0(MProgram PSkip)))(MProgram local_body).
Lemma mixed_scoped_frame_effect : mixed_tree_effect_run choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
  frame_world mixed_scoped_frame_body scoped_frame_after scoped_events.
Proof.
  change(mixed_tree_effect_run choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    frame_world mixed_scoped_frame_body scoped_frame_after
    ([Allocated 3 0;Allocated 4 0;Released 4;Released 3]++[Existing(Wrote 1)])).
  eapply MTE_sequence with(middle:=outer_clean).
  - eapply MTE_local with(address:=3)(entered:=outer_alloc)(middle:=inner_clean)(events:=[Allocated 4 0;Released 4]).
    + constructor; split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
    + eapply MTE_local with(address:=4)(entered:=inner_alloc)(middle:=inner_alloc)(events:=[]).
      * constructor; split; [discriminate|]. split; [reflexivity|intros[[Eq|Eq]|Eq]; discriminate].
      * apply MTE_program with(events:=[]); constructor.
      * econstructor; [right; reflexivity|discriminate|reflexivity].
    + econstructor; [split; [left; right; reflexivity|discriminate]|discriminate|reflexivity].
  - apply MTE_program with(events:=[Wrote 1]); econstructor.
    + constructor; reflexivity.
    + constructor; constructor.
    + econstructor; [split; [split; [left; left; left; reflexivity|discriminate]|discriminate]|discriminate|reflexivity].
Qed.
Lemma mixed_scoped_frame_prefix : mixed_tree_effect_prefix choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
  local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after scoped_events.
Proof.
  change(mixed_tree_effect_prefix choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after([]++scoped_events)).
  eapply MTEP_step with(value:=7); [constructor| |discriminate|exact mixed_scoped_frame_effect].
  constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
Qed.

Theorem mixed_nonempty_predicate_frame_has_havoc_model :
  seed_realizes choice_pred parameter_nl(fun _=>0)0(fst(loop_seed(fun _=>true)select_first frame_state 0))
    (snd(loop_seed(fun _=>true)select_first frame_state 0))scoped_frame_after.
Proof.
  eapply(@mixed_tree_seed_from_footprints choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after scoped_events frame_state 0(fun _=>true)select_first(union_perm one two)).
  - exact choice_local.
  - exact mixed_scoped_frame_prefix.
  - exact frame_model.
  - intros z H; contradiction.
  - intros a H; exact H.
  - exact scoped_frame_footprints.
Qed.
Theorem mixed_overlapping_caches_are_preserved :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)scoped_frame_after)duplicate_caches.
Proof.
  eapply mixed_tree_cache_from_footprints; [exact choice_local|exact mixed_scoped_frame_prefix|exact duplicate_cache_witnesses].
Qed.
Theorem mixed_scoped_effects_describe_real_execution :
  mixed_tree_runs hybrid_bit_impl(fun _=>0)frame_world mixed_scoped_frame_body scoped_frame_after /\
  traced_frame(project_events scoped_events)frame_world scoped_frame_after /\
  traced_storage(project_events scoped_events)frame_world scoped_frame_after.
Proof.
  split; [eapply mixed_tree_effect_is_actual; exact mixed_scoped_frame_effect|].
  exact(mixed_tree_effects_preserve mixed_scoped_frame_effect).
Qed.
Example frame_retains_unmodified_cell :
  wperm scoped_frame_after 2 /\wmem scoped_frame_after 2=Some(0,Some 9).
Proof. split; [split; [split; [left; left; right; reflexivity|discriminate]|discriminate]|reflexivity]. Qed.
Example mixed_release_is_not_a_scalar_write :
  ~events_preserve_storage(project_events scoped_events)3.
Proof. exact released_local_is_not_a_havoc_candidate. Qed.

(* Calls are covered from actual successful CPS verification, rather than an
   assumed calls-ready premise. Both nondeterministic callee outcomes qualify. *)
Theorem verified_mixed_bit_has_actual_effects after :
  program_runs hybrid_bit_impl(fun _=>0)caller_world hybrid_bit_program after ->
  exists events,mixed_effect_run no_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    caller_world hybrid_bit_program after events /\traced_frame events caller_world after /\traced_storage events caller_world after.
Proof.
  intro Actual.
  apply(@verified_mixed_execution_has_effects hybrid_bit_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater mixed_bit_specs 0 hybrid_caller_state caller_world(fun _=>0)0[]
    (fun _=>pass_arm)mixed_bit_log after).
  - exact mixed_bit_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact nested_contract_program_executes_both_symbolic_branches.
  - exact mixed_bit_log_valid.
  - exact Actual.
Qed.
Theorem both_mixed_call_results_have_effects :
  (exists events,mixed_effect_run no_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    caller_world hybrid_bit_program hybrid_bit_zero_final events) /\
  (exists events,mixed_effect_run no_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    caller_world hybrid_bit_program hybrid_bit_one_final events).
Proof.
  split.
  - destruct(verified_mixed_bit_has_actual_effects hybrid_bit_zero_trace)as[events[E Rest]]; eauto.
  - destruct(verified_mixed_bit_has_actual_effects hybrid_bit_one_trace)as[events[E Rest]]; eauto.
Qed.
