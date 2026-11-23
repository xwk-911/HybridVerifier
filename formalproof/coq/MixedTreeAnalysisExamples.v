From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport MemoryFrame WriteCPS AssignmentCPS ProgramExec HybridContracts HybridProgram HybridEffects
  Havoc HavocExit DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes StructuredProgram StructuredEffects StructuredFrames
  EffectAnalysis OwnedCallAnalysis FootprintFrames StructuredAnalysis StructuredFootprints
  SourceExamples StorageExamples PrecisionExample HybridContractsExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples FootprintExamples
  StructuredEffectsExamples MixedAssertions MixedProgram MixedTree MixedProgramExamples MixedEffects
  MixedTreeEffects MixedTreeFrames MixedEffectAnalysis MixedTreeAnalysis MixedTreeFootprints MixedFrameExamples.
Import ListNotations.

Definition mixed_shadow_assignment := MLocal 31 3 0(MProgram local_body).
Definition mixed_shadow_written := written_world outer_alloc 3 0 0.
Definition mixed_shadow_after := released_world mixed_shadow_written 3(wenv frame_world).
Definition mixed_shadow_trace := [Allocated 3 0;Existing(Wrote 3);Released 3].
Lemma mixed_shadow_actual_effect : mixed_tree_effect_run choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
  frame_world mixed_shadow_assignment mixed_shadow_after mixed_shadow_trace.
Proof.
  eapply MTE_local with(address:=3)(entered:=outer_alloc)(middle:=mixed_shadow_written)(events:=[Existing(Wrote 3)]).
  - constructor; split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
  - apply MTE_program with(events:=[Wrote 3]); econstructor.
    + constructor; reflexivity.
    + constructor; constructor.
    + econstructor; [right; reflexivity|discriminate|reflexivity].
  - econstructor; [right; reflexivity|discriminate|reflexivity].
Qed.
Lemma mixed_shadow_is_call_free : mixed_tree_call_free mixed_shadow_assignment.
Proof. intros fn es[Eq|[]]; discriminate. Qed.
Theorem mixed_shadow_write_not_an_outer_write : mixed_tree_write_hints mixed_shadow_assignment=[].
Proof. reflexivity. Qed.
Theorem mixed_shadow_keeps_outer_value : wperm mixed_shadow_after 1 /\wmem frame_world 1=wmem mixed_shadow_after 1.
Proof.
  destruct(@mixed_tree_writes_preserve choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)
    frame_world mixed_shadow_assignment mixed_shadow_after mixed_shadow_trace 1 mixed_shadow_actual_effect
    (@mixed_tree_call_free_protection mixed_shadow_assignment choice_pred parameter_nl mixed_bit_specs(fun _=>0)(wenv frame_world)1 mixed_shadow_is_call_free)
    (@mixed_syntactic_writes_protect mixed_shadow_assignment(wenv frame_world)1 ltac:(intros[[]|[x[[] E]]]))
    ltac:(left; reflexivity))as[Protected Own].
  exact(@traced_memory _ _ _(proj1(mixed_tree_effects_preserve mixed_shadow_actual_effect))1 ltac:(left; reflexivity)Protected).
Qed.
Theorem mixed_shadow_scope_has_real_write_and_release :
  wmem mixed_shadow_written 3=Some(0,Some 0) /\wmem mixed_shadow_after 3=None /\wenv mixed_shadow_after=wenv frame_world.
Proof. repeat split; reflexivity. Qed.
Theorem mixed_later_outer_assignment_is_still_visible :
  mixed_tree_write_hints(MSequence mixed_shadow_assignment(MProgram local_body))=[LocalWrite 3].
Proof. reflexivity. Qed.
Theorem nested_mixed_shadow_writes_are_hidden :
  mixed_tree_write_hints(MLocal 30 3 0(MSequence mixed_shadow_assignment(MProgram local_body)))=[].
Proof. reflexivity. Qed.
Definition mixed_indirect_body := MLocal 31 3 0(MProgram(PAssign 9(DerefLvalue(CAtom(ELocal 3 0)))(CAtom(EValue(Lit 0)))0)).
Theorem mixed_indirect_writes_stay_conservative :
  mixed_tree_write_hints mixed_indirect_body=[UnknownWrite] /\
  forall a,may_write(mixed_tree_write_hints mixed_indirect_body)(wenv frame_world)a.
Proof. split; [reflexivity|intros a; left; left; reflexivity]. Qed.
Definition mixed_alias_environment : cenv := fun x=>if Nat.eq_dec x 3 then Some 1 else if Nat.eq_dec x 4 then Some 1 else None.
Definition mixed_write_alias := MLocal 31 3 0(MProgram(PAssign 9(LocalLvalue 4)(CAtom(EValue(Lit 0)))0)).
Theorem mixed_another_alias_is_not_hidden : may_write(mixed_tree_write_hints mixed_write_alias)mixed_alias_environment 1.
Proof. right; exists 4; split; [left; reflexivity|reflexivity]. Qed.

Lemma mixed_scoped_example_call_free : mixed_tree_call_free mixed_scoped_frame_body.
Proof. split; [intros fn es F; contradiction|intros fn es[Eq|[]]; discriminate]. Qed.
Lemma mixed_scoped_example_analysis : mixed_tree_analyzed_heap choice_pred parameter_nl mixed_bit_specs(fun _=>0)
  (wenv frame_world)mixed_scoped_frame_body(h(freeze frame_state))(wmem frame_world)(union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|]. split.
  - split; [exact A_one|]. split; [intros a Own; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free|exact I].
  - exists two,(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [right; exact B_two|]. split; [intros a Own; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free|exact second_is_unwritten].
    + intros a F; contradiction.
Qed.
Theorem mixed_syntax_computes_scoped_havoc :
  select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body)private_cell=true /\
  select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body)(Storage choice_cell)=false.
Proof. split; reflexivity. Qed.
Theorem mixed_syntax_analysis_reconstructs_actual_seed :
  seed_realizes choice_pred parameter_nl(fun _=>0)0
    (fst(loop_seed(fun _=>true)(select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body))frame_state 0))
    (snd(loop_seed(fun _=>true)(select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body))frame_state 0))scoped_frame_after.
Proof.
  eapply(@mixed_tree_analyzed_seed choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)no_solver
    local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after scoped_events frame_state 0(fun _=>true)(union_perm one two)).
  - exact no_solver_sound.
  - exact choice_local.
  - exact mixed_scoped_frame_prefix.
  - exact frame_model.
  - intros z H; contradiction.
  - intros a H; exact H.
  - exact mixed_scoped_example_analysis.
Qed.
Theorem mixed_syntax_analysis_keeps_overlapping_caches :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)scoped_frame_after)duplicate_caches.
Proof.
  eapply mixed_tree_cache_from_syntax; [exact choice_local|exact mixed_scoped_frame_prefix|].
  intros r Member; assert(r=Bcache)as->by(destruct Member as[<-|[<-|[]]]; reflexivity).
  exists two; split; [intros a H; right; exact H|]. split; [exact B_two|].
  split; [intros a Own; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free|exact second_is_unwritten].
Qed.
