From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport MemoryFrame WriteCPS AssignmentCPS ProgramExec HybridContracts HybridProgram HybridEffects
  Havoc HavocExit DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes StructuredProgram StructuredEffects StructuredFrames
  EffectAnalysis OwnedCallAnalysis FootprintFrames StructuredAnalysis StructuredFootprints
  SourceExamples StorageExamples PrecisionExample HybridContractsExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples FootprintExamples
  StructuredEffectsExamples.
Import ListNotations.

Definition shadow_assignment := SLocal 31 3 0(SProgram local_body).
Definition shadow_written := written_world outer_alloc 3 0 0.
Definition shadow_after := released_world shadow_written 3(wenv frame_world).
Definition shadow_trace := [Allocated 3 0;Existing(Wrote 3);Released 3].
Lemma shadow_actual_effect : structured_effect_run choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  frame_world shadow_assignment shadow_after shadow_trace.
Proof.
  eapply SE_local with(address:=3)(entered:=outer_alloc)(middle:=shadow_written)(events:=[Existing(Wrote 3)]).
  - constructor; split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
  - apply SE_program with(events:=[Wrote 3]); econstructor.
    + constructor; reflexivity.
    + constructor; constructor.
    + econstructor; [right; reflexivity|discriminate|reflexivity].
  - econstructor; [right; reflexivity|discriminate|reflexivity].
Qed.
Lemma shadow_is_call_free : structured_call_free shadow_assignment.
Proof. intros fn es[Eq|[]]; discriminate. Qed.
Theorem shadow_write_not_an_outer_write : structured_write_hints shadow_assignment=[].
Proof. reflexivity. Qed.
Theorem shadow_keeps_outer_value : wperm shadow_after 1 /\wmem frame_world 1=wmem shadow_after 1.
Proof.
  destruct(@structured_writes_preserve choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    frame_world shadow_assignment shadow_after shadow_trace 1 shadow_actual_effect
    (@call_free_protection shadow_assignment choice_pred parameter_nl hybrid_bit_specs(fun _=>0)(wenv frame_world)1 shadow_is_call_free)
    (@syntactic_writes_protect shadow_assignment(wenv frame_world)1 ltac:(intros[[]|[x[[] E]]]))
    ltac:(left; reflexivity))as[Protected Own].
  exact(@traced_memory _ _ _(proj1(structured_effects_preserve shadow_actual_effect))1 ltac:(left; reflexivity)Protected).
Qed.
Theorem shadow_scope_has_real_write_and_release :
  wmem shadow_written 3=Some(0,Some 0) /\wmem shadow_after 3=None /\wenv shadow_after=wenv frame_world.
Proof. repeat split; reflexivity. Qed.
Theorem later_outer_assignment_is_still_visible :
  structured_write_hints(SSequence shadow_assignment(SProgram local_body))=[LocalWrite 3].
Proof. reflexivity. Qed.
Theorem nested_shadow_writes_are_hidden :
  structured_write_hints(SLocal 30 3 0(SSequence shadow_assignment(SProgram local_body)))=[].
Proof. reflexivity. Qed.
Definition indirect_body := SLocal 31 3 0(SProgram(PAssign 9(DerefLvalue(CAtom(ELocal 3 0)))(CAtom(EValue(Lit 0)))0)).
Theorem indirect_writes_stay_conservative :
  structured_write_hints indirect_body=[UnknownWrite] /\
  forall a,may_write(structured_write_hints indirect_body)(wenv frame_world)a.
Proof. split; [reflexivity|intros a; left; left; reflexivity]. Qed.
Definition alias_environment : cenv := fun x=>if Nat.eq_dec x 3 then Some 1 else if Nat.eq_dec x 4 then Some 1 else None.
Definition write_alias := SLocal 31 3 0(SProgram(PAssign 9(LocalLvalue 4)(CAtom(EValue(Lit 0)))0)).
Theorem another_alias_is_not_hidden : may_write(structured_write_hints write_alias)alias_environment 1.
Proof. right; exists 4; split; [left; reflexivity|reflexivity]. Qed.

Lemma scoped_example_call_free : structured_call_free scoped_frame_body.
Proof. split; [intros fn es F; contradiction|intros fn es[Eq|[]]; discriminate]. Qed.
Lemma scoped_example_analysis : structured_analyzed_heap choice_pred parameter_nl hybrid_bit_specs(fun _=>0)
  (wenv frame_world)scoped_frame_body(h(freeze frame_state))(wmem frame_world)(union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|]. split.
  - split; [exact A_one|]. split; [intros a Own; apply call_free_protection,scoped_example_call_free|exact I].
  - exists two,(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [right; exact B_two|]. split; [intros a Own; apply call_free_protection,scoped_example_call_free|exact second_is_unwritten].
    + intros a F; contradiction.
Qed.
Theorem syntax_computes_scoped_havoc :
  select_havoc no_solver frame_state(structured_write_hints scoped_frame_body)private_cell=true /\
  select_havoc no_solver frame_state(structured_write_hints scoped_frame_body)(Storage choice_cell)=false.
Proof. split; reflexivity. Qed.
Theorem syntax_analysis_reconstructs_actual_seed :
  seed_realizes choice_pred parameter_nl(fun _=>0)0
    (fst(loop_seed(fun _=>true)(select_havoc no_solver frame_state(structured_write_hints scoped_frame_body))frame_state 0))
    (snd(loop_seed(fun _=>true)(select_havoc no_solver frame_state(structured_write_hints scoped_frame_body))frame_state 0))scoped_frame_after.
Proof.
  eapply(@structured_analyzed_seed choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)no_solver
    local_guard scoped_frame_body frame_world 1 scoped_frame_after scoped_events frame_state 0(fun _=>true)(union_perm one two)).
  - exact no_solver_sound.
  - exact choice_local.
  - exact actual_scoped_frame_prefix.
  - exact frame_model.
  - intros z H; contradiction.
  - intros a H; exact H.
  - exact scoped_example_analysis.
Qed.
Theorem syntax_analysis_keeps_overlapping_caches :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)scoped_frame_after)duplicate_caches.
Proof.
  eapply structured_cache_from_syntax; [exact choice_local|exact actual_scoped_frame_prefix|].
  intros r Member; assert(r=Bcache)as->by(destruct Member as[<-|[<-|[]]]; reflexivity).
  exists two; split; [intros a H; right; exact H|]. split; [exact B_two|].
  split; [intros a Own; apply call_free_protection,scoped_example_call_free|exact second_is_unwritten].
Qed.
