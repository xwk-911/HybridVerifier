From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame
  HybridCallBoundary MixedAssertions MixedContractKinds MixedCallBoundary MixedTemplateCall
  TemplateCall SourceExamples HybridTemplateExamples HybridProgramExamples MixedProgramExamples
  FiniteExecution ScopedExamples WriteBounds CallBounds WriteCPS ReturnCall HybridTemplateCall ReadCPS EvalModes HybridProgram MixedProgram.
Import ListNotations.

(* An imprecise call may change an owned cell absent from its explicit
   pre/post footprints.  The extra write is optional, so progress does not
   require the caller to own that cell. *)
Definition external_bit_impl : function_semantics := fun fn args before result after =>
  exists middle, (middle=before \/ concrete_write before 2 0 0 middle) /\
    hybrid_bit_impl fn args middle result after.

Lemma external_write_preserves_bit_pre rho args before after pc kind :
  concrete_write before 2 0 0 after ->
  mixed_kind_meaning no_pred parameter_nl rho args before nested_bit_pre kind pc ->
  mixed_kind_meaning no_pred parameter_nl rho args after nested_bit_pre kind pc.
Proof.
  intros Write [ka[kb[Kind[pa[pb[D[J[[Ka Left][Kb Right]]]]]]]]].
  exists ka,kb; split; [exact Kind|]. exists pa,pb; split; [exact D|].
  split; [exact J|]. split; [|split; assumption]. split; [exact Ka|].
  destruct args as[|a rest]; cbn in Left|-*; [contradiction|].
  destruct Left as[[Own[Nonzero[old Value]]]Empty].
  inversion Write; subst; split; [|exact Empty]. split; [exact Own|].
  split; [exact Nonzero|]. cbn; unfold write; destruct(Nat.eq_dec a 2).
  - exists 0; reflexivity.
  - exists old; exact Value.
Qed.

Lemma external_bit_contract fn : mixed_declared_contract no_pred parameter_nl
  external_bit_impl fn no_private nested_bit_pre nested_bit_post.
Proof.
  intros rho args before pc kind Sub Pre.
  destruct (mixed_bit_contract fn rho args before pc kind Sub Pre) as [Exists _].
  split.
  - destruct Exists as[v[after Actual]]; exists v,after,before; auto.
  - intros v after [middle[[Same|Write]Actual]].
    + subst middle; exact(proj2(mixed_bit_contract fn rho args before pc kind Sub Pre) v after Actual).
    + assert(wperm middle=wperm before)as Perm by(inversion Write; reflexivity).
      assert(wenv middle=wenv before)as Env by(inversion Write; reflexivity).
      assert(subperm pc(wperm middle))as Sm by(rewrite Perm; exact Sub).
      pose proof(external_write_preserves_bit_pre rho args before middle pc kind Write Pre)as Pm.
      destruct(proj2(mixed_bit_contract fn rho args middle pc kind Sm Pm) v after Actual)
        as[pp[Effect[Post[Sp Dis]]]].
      destruct Pre as[ka[kb[K[pa[pb[D[J[[Ka Left][Kb Right]]]]]]]]]; subst ka kb; cbn in K; subst kind.
      exists pp; split.
      * constructor; [intros a F; contradiction|intros a F; contradiction|].
        rewrite <-Env; exact(protected_environment Effect).
      * split; [exact Post|]. split; [exact Sp|intros a Own F; contradiction].
Qed.

Lemma external_bit_finite : functions_preserve_finiteness external_bit_impl.
Proof.
  intros fn args before result after Fin[middle[[Same|Write]Actual]].
  - subst middle; eapply bit_calls_are_finite; eauto.
  - eapply bit_calls_are_finite; [|exact Actual]. eapply write_preserves_finiteness; eauto.
Qed.

Lemma external_bit_interfaces : mixed_interfaces no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater mixed_bit_specs external_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact external_bit_contract.
  - intro fn; exact choose_pair_scoped.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
Qed.
