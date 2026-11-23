From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  QuantifiedAssertions QuantifiedSupport ProductionBinders ConsumeSplit ConditionalConsume MixedAssertions MixedContractKinds
  MixedConsumeTagged MixedMatching MixedConsumeCPS RetainedHeap RetainedTaggedSoundness MixedRetainedFootprints
  HybridProgramExamples MixedProgramExamples SourceExamples StorageExamples PrecisionExample FootprintExamples
  StructuredEffectsExamples MixedTreeAnalysis MixedTreeFootprints MixedTreeAnalysisExamples MixedFrameExamples.
Import ListNotations.
Definition retention_nl : nl_interpretation := fun _ _ _=>True.
Definition retain_predicates r := match r with Predicate _ _=>true|Storage _=>false end.
Definition retention_formula := HOr(HPhi QEmp)(HNL 0[]QEmp).
Definition retention_plan := PlanRight PlanAtom.
Definition retention_attempt := consume_mixed_tagged choice_pred retention_nl(fun _ _=>false)no_solver retain_predicates 81
  frame_state retention_formula retention_plan[](fun _ out ll=>(true,ll)).
Definition retention_log := Eval cbv in snd retention_attempt.
Example nl_retention_really_runs : retention_attempt=(true,retention_log) /\length retention_log=2.
Proof. split; reflexivity. Qed.
Lemma retention_log_valid : log_valid choice_pred retention_nl retention_log.
Proof.
  constructor.
  - intros rho w M; exists(fun _=>False); split; [intros a F; contradiction|]. split; [exact I|intros a F; contradiction].
  - constructor; [|constructor]. intros rho w M; exists(fun _=>False); split; [intros a F; contradiction|].
    right; split; [exact I|intros a F; contradiction].
Qed.
Lemma retention_model : models choice_pred retention_nl(fun _=>0)frame_state frame_world.
Proof. destruct frame_model as[H[O[E[P N]]]]; repeat split; try assumption; constructor. Qed.
Lemma retained_predicate_analysis : mixed_tree_analyzed_heap choice_pred retention_nl mixed_bit_specs(fun _=>0)
  (wenv frame_world)mixed_scoped_frame_body(filter retain_predicates(h(freeze frame_state)))(wmem frame_world)two.
Proof.
  exists two,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; cbn; tauto|]. split.
  - split; [right; exact B_two|]. split; [intros a H; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free|exact second_is_unwritten].
  - intros a F; contradiction.
Qed.
Theorem actual_nl_consume_preserves_chosen_predicate_footprint :
  exists pc kind out ll lf,subperm pc(wperm frame_world) /\
    mixed_kind_meaning choice_pred retention_nl(fun _=>0)[]frame_world retention_formula kind pc /\
    symbolic_models choice_pred(fun _=>0)(freeze out)(transfer frame_world pc) /\
    (true, ll)=(true,lf) /\log_valid choice_pred retention_nl lf /\
    (kind=true ->exists q,subperm q two /\mixed_tree_analyzed_heap choice_pred retention_nl mixed_bit_specs(fun _=>0)
      (wenv frame_world)mixed_scoped_frame_body(h(freeze out))(wmem frame_world)q).
Proof.
  destruct(@consume_mixed_tagged_inherited_frame choice_pred retention_nl(fun _=>0)(fun _ _=>false)no_solver retain_predicates 81
    frame_state frame_world retention_formula retention_plan[](fun _ out ll=>(true,ll))retention_log
    no_solver_sound ltac:(intros id args E; discriminate)retention_model
    ltac:(split; [constructor|discriminate])ltac:(intros kind next logs vc H; exact H)
    (proj1 nl_retention_really_runs)retention_log_valid)
    as[pc[kind[out[ll[lf[Sub[Inv[Residual[Wf[CacheRet[Layout[End[Vl[Vf Inherit]]]]]]]]]]]]]].
  exists pc,kind,out,ll,lf; split; [exact Sub|]. split; [exact Inv|]. split; [exact Residual|].
  split; [exact End|]. split; [exact Vf|]. intro Kind.
  apply(Inherit mixed_bit_specs(wenv frame_world)mixed_scoped_frame_body retain_predicates(wmem frame_world)two retained_predicate_analysis).
  exact(proj1(Layout Kind)).
Qed.
Theorem alternate_predicate_footprint_is_not_inherited :
  choice_pred 0[]two_memory one /\choice_pred 0[]two_memory two /\~subperm one two.
Proof. split; [left; exact A_one|]. split; [right; exact B_two|]. intro Sub; specialize(Sub 1 eq_refl); discriminate. Qed.
Lemma retained_length xs ys : retained_resources xs ys ->length xs<=length ys.
Proof. intro H; induction H; cbn; lia. Qed.
Theorem membership_cannot_duplicate_a_resource :
  incl[Predicate 0[];Predicate 0[]][Predicate 0[]] /\
  ~retained_resources[Predicate 0[];Predicate 0[]][Predicate 0[]].
Proof.
  split; [intros r[<-|[<-|[]]]; left; reflexivity|]. intro H; pose proof(retained_length _ _ H); cbn in H0; lia.
Qed.
