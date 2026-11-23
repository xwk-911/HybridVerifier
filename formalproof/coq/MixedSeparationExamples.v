From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions PredicatePrecision QuantifiedSupport MemoryFrame WriteCPS AssignmentCPS ProgramExec HybridContracts HybridProgram HybridEffects
  Havoc HavocExit DeclarationCPS ScopeExitCPS RecursiveLoopPrefixes StructuredProgram StructuredEffects StructuredFrames
  EffectAnalysis OwnedCallAnalysis FootprintFrames StructuredAnalysis StructuredFootprints
  SourceExamples StorageExamples PrecisionExample HybridContractsExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples FootprintExamples
  StructuredEffectsExamples MixedAssertions MixedProgram MixedTree MixedProgramExamples MixedEffects
  MixedTreeEffects MixedTreeFrames MixedEffectAnalysis MixedTreeAnalysis MixedTreeFootprints MixedFrameExamples MixedTreeAnalysisExamples MixedLoopRules MixedFrameVCSeparation MixedPrefixSeparation.
Import ListNotations.

Definition separation_state := State(Snapshot false[][Storage choice_cell][][(3,Lit 1)][])[].
Definition separation_invariant := HOr(HPhi(QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 0))))))
  (HNL 0[](QAtom(QData(QFree(Lit 1))0(Some(QFree(Lit 7)))))).
Definition separation_selected := select_havoc no_solver separation_state(mixed_tree_write_hints mixed_scoped_frame_body).
Lemma separation_model : models choice_pred parameter_nl(fun _=>0)separation_state frame_world.
Proof.
  split.
  - exists two; split; [intros a H; right; exact H|].
    exists two,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; cbn; tauto|]. split; [exact B_two|intros a F; contradiction].
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma separation_analysis : mixed_tree_analyzed_heap choice_pred parameter_nl mixed_bit_specs(fun _=>0)
  (wenv frame_world)mixed_scoped_frame_body(h(freeze separation_state))(wmem frame_world)two.
Proof.
  exists two,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; cbn; tauto|]. split.
  - split; [exact B_two|]. split; [intros a H; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free|exact I].
  - intros a F; contradiction.
Qed.
Lemma separation_frame_vc_valid : vc_valid choice_pred parameter_nl
  (HVC 0(freeze(fst(loop_seed(fun _=>true)separation_selected separation_state 0)))
    (mixed_local_frame_goal choice_pred parameter_nl(fst(loop_seed(fun _=>true)separation_selected separation_state 0))separation_invariant)).
Proof.
  intros rho w Model pc po Sub Inv Heap a Own Rest.
  change(heap_meaning choice_pred rho[Storage choice_cell](wmem w)po)in Heap.
  destruct Heap as[p2[pe[D[J[[Nonzero[Value Foot]]Empty]]]]].
  assert(a=2)as Addr.
  { apply J in Rest; destruct Rest as[R|E]; [apply Foot,R|exfalso; exact(Empty a E)]. }
  subst a; cbn in Inv; destruct Inv as[[_[_ P]]|[_[_[_ P]]]]; apply P in Own; discriminate.
Qed.
Lemma separation_invariant_at_exit : mixed_meaning choice_pred parameter_nl(fun _=>0)[]scoped_frame_after separation_invariant one.
Proof. left; split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. Qed.
Theorem actual_nonempty_exit_frame_is_derived pc :
  subperm pc(wperm scoped_frame_after) ->mixed_meaning choice_pred parameter_nl(fun _=>0)[]scoped_frame_after separation_invariant pc ->
  disjoint pc two.
Proof.
  intros Sub Inv.
  eapply(@mixed_prefix_frame_vc_separates choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)no_solver
    local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after scoped_events separation_state 0(fun _=>true)two separation_invariant pc).
  - exact no_solver_sound.
  - exact choice_local.
  - exact mixed_scoped_frame_prefix.
  - exact separation_model.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros a H; right; exact H.
  - exact separation_analysis.
  - exact separation_frame_vc_valid.
  - exact Sub.
  - exact Inv.
Qed.
Theorem overlapping_retained_frame_vc_is_rejected : ~vc_valid choice_pred parameter_nl
  (HVC 0(freeze(fst(loop_seed(fun _=>true)(select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body))frame_state 0)))
    (mixed_local_frame_goal choice_pred parameter_nl
      (fst(loop_seed(fun _=>true)(select_havoc no_solver frame_state(mixed_tree_write_hints mixed_scoped_frame_body))frame_state 0))separation_invariant)).
Proof.
  intro VC.
  assert(disjoint one(union_perm one two))as D.
  { eapply(@mixed_prefix_frame_vc_separates choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)no_solver
      local_guard mixed_scoped_frame_body frame_world 1 scoped_frame_after scoped_events frame_state 0(fun _=>true)
      (union_perm one two)separation_invariant one).
    - exact no_solver_sound.
    - exact choice_local.
    - exact mixed_scoped_frame_prefix.
    - exact frame_model.
    - intros z H; contradiction.
    - intros z H; contradiction.
    - intros a H; exact H.
    - exact mixed_scoped_example_analysis.
    - exact VC.
    - intros a Eq; change(a=1)in Eq; subst a; repeat split; try discriminate; left; left; left; reflexivity.
    - exact separation_invariant_at_exit. }
  exact(D 1 eq_refl(or_introl eq_refl)).
Qed.
