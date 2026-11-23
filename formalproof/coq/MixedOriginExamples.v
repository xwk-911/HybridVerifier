From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
  QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame ProgramExec EffectAnalysis Havoc HavocExit TracedLoopExit
  MixedAssertions MixedProgram MixedTree MixedContractKinds MixedConsumeTagged RetainedHeap RetainedTaggedSoundness
  MixedTreeEffects MixedTreeAnalysis MixedTreeFootprints MixedAnalysisAgreement MixedCacheOrigin
  SourceExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples StorageExamples PrecisionExample FootprintExamples StructuredEffectsExamples MixedProgramExamples
  MixedFrameExamples MixedTreeAnalysisExamples MixedSeparationExamples.
Import ListNotations.
Definition duplicate_origin := with_mode(with_heaps separation_state[Storage choice_cell][Storage choice_cell;Storage choice_cell])true.
Definition duplicate_selected := select_havoc no_solver duplicate_origin(mixed_tree_write_hints mixed_scoped_frame_body).
Lemma duplicate_origin_model : models choice_pred parameter_nl(fun _=>0)duplicate_origin frame_world.
Proof.
  destruct separation_model as[Heap[Opt[Env[Path NL]]]]; split; [exact Heap|]. split.
  - constructor; [exists two; split; [intros a H; right; exact H|exact B_two]|].
    constructor; [exists two; split; [intros a H; right; exact H|exact B_two]|constructor].
  - split; [exact Env|]. split; [exact Path|exact NL].
Qed.
Lemma duplicate_origin_calls_protected : cache_origin_protected choice_pred parameter_nl mixed_bit_specs(fun _=>0)
  frame_world mixed_scoped_frame_body(hopt(freeze duplicate_origin)).
Proof.
  assert(exists p,subperm p(wperm frame_world) /\resource_meaning choice_pred(fun _=>0)(Storage choice_cell)(wmem frame_world)p /\
    mixed_tree_footprint_protected choice_pred parameter_nl mixed_bit_specs(fun _=>0)(wenv frame_world)mixed_scoped_frame_body p)as One.
  { exists two; split; [intros a H; right; exact H|]. split; [exact B_two|].
    intros a H; apply mixed_tree_call_free_protection,mixed_scoped_example_call_free. }
  constructor; [exact One|constructor; [exact One|constructor]].
Qed.
Example both_duplicate_caches_survive_filter : surviving_cache no_solver duplicate_selected duplicate_origin=[Storage choice_cell;Storage choice_cell].
Proof. reflexivity. Qed.
Lemma duplicate_source_write_check : Forall(fun r=>cache_unwrittenb no_solver duplicate_origin mixed_scoped_frame_body r=true)
  (surviving_cache no_solver duplicate_selected duplicate_origin).
Proof. repeat constructor. Qed.
Theorem duplicate_and_ordinary_overlap_survive_actual_loop :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)scoped_frame_after)
    (surviving_cache no_solver duplicate_selected duplicate_origin).
Proof.
  eapply(@actual_surviving_caches_preserved choice_pred parameter_nl mixed_bit_specs hybrid_bit_impl(fun _=>0)(fun _=>0)
    no_solver duplicate_selected duplicate_origin frame_world mixed_scoped_frame_body duplicate_origin local_guard 1 scoped_frame_after scoped_events 0).
  - exact no_solver_sound.
  - exact choice_local.
  - exact duplicate_origin_model.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros z H; reflexivity.
  - apply retained_refl.
  - exact duplicate_origin_calls_protected.
  - exact duplicate_source_write_check.
  - exact mixed_scoped_frame_prefix.
Qed.
Example written_cache_is_rejected_by_source_check :
  cache_unwrittenb no_solver duplicate_origin mixed_scoped_frame_body(Storage(Cell(Lit 1)0(Some(Lit 7))))=false.
Proof. reflexivity. Qed.
Definition precise_cache_attempt := consume_mixed_tagged choice_pred parameter_nl(fun _ _=>false)no_solver(fun _=>false)82
  duplicate_origin(HPhi QEmp)PlanAtom[](fun _ out ll=>(Nat.eqb(length(hopt(freeze out)))2,ll)).
Definition precise_cache_log := Eval cbv in snd precise_cache_attempt.
Example pure_consumption_really_retains_two_caches : precise_cache_attempt=(true,precise_cache_log) /\length precise_cache_log=2.
Proof. split; reflexivity. Qed.
Lemma precise_cache_log_valid : log_valid choice_pred parameter_nl precise_cache_log.
Proof.
  constructor; [|constructor; [|constructor]]; intros rho w Model; exists(fun _=>False); split; intros a F; contradiction.
Qed.
Theorem pure_consume_semantics_and_cache_origin_share_output :
  exists pc kind out ll lf,subperm pc(wperm frame_world) /\mixed_kind_meaning choice_pred parameter_nl(fun _=>0)[]frame_world(HPhi QEmp)kind pc /\
    symbolic_models choice_pred(fun _=>0)(freeze out)(transfer frame_world pc) /\
    retained_resources(hopt(freeze out))(hopt(freeze duplicate_origin)) /\
    (Nat.eqb(length(hopt(freeze out)))2,ll)=(true,lf) /\log_valid choice_pred parameter_nl lf.
Proof.
  destruct(@consume_mixed_tagged_sound_retained choice_pred parameter_nl(fun _=>0)(fun _ _=>false)no_solver(fun _=>false)82
    duplicate_origin frame_world(HPhi QEmp)PlanAtom[](fun _ out ll=>(Nat.eqb(length(hopt(freeze out)))2,ll))precise_cache_log
    no_solver_sound ltac:(intros id args E; discriminate)duplicate_origin_model
    ltac:(split; [repeat constructor|discriminate])
    ltac:(intros kind out ll v H; exact H)(proj1 pure_consumption_really_retains_two_caches)precise_cache_log_valid)
    as[pc[kind[out[ll[lf[Sub[Inv[Residual[Wf[Layout[Ret[CacheRet[Filtered[End[Vl Vf]]]]]]]]]]]]]]].
  exists pc,kind,out,ll,lf; tauto.
Qed.
Example frame_analysis_survives_a_fresh_symbol :
  mixed_tree_analyzed_heap choice_pred parameter_nl mixed_bit_specs(assign_symbol(fun _=>0)0 91)
    (wenv frame_world)mixed_scoped_frame_body(h(freeze separation_state))(wmem frame_world)two.
Proof.
  eapply mixed_analyzed_heap_agree; [| |exact separation_analysis]; intros z H; contradiction.
Qed.

From HybridQCP Require Import Expressions ConditionalEval CallArguments ConsumeFrame HybridEffects MixedEffectAnalysis RetainedFootprintExamples MixedOriginLoop StructuredProgram.
Definition unprotected_cache_body := MProgram(PCall 10 40[CAtom(EValue(Lit 1))]3 0).
Lemma unprotected_cache_address a : wperm frame_world a ->
  ~mixed_tree_call_protection choice_pred retention_nl mixed_bit_specs(fun _=>0)(wenv frame_world)a unprotected_cache_body.
Proof.
  intros Own Protect.
  assert(arguments_evaluate(fun _=>0)frame_world[CAtom(EValue(Lit 1))][1])as Args by(repeat constructor).
  assert(mixed_kind_meaning choice_pred retention_nl(fun _=>0)[1]frame_world nested_bit_pre true(fun _=>False))as Pre.
  { exists true,false; split; [reflexivity|]. exists(fun _=>False),(fun _=>False).
    split; [intros x F; contradiction|]. split; [intro x; cbn; tauto|]. split.
    - split; [reflexivity|]. split; [exact I|intros x F; contradiction].
    - split; [reflexivity|intros x F; contradiction]. }
  exact(Protect 40[CAtom(EValue(Lit 1))][1]frame_world(fun _=>False)true
    (or_introl eq_refl)eq_refl Args ltac:(intros x F; contradiction)Pre Own).
Qed.
Theorem protecting_all_original_caches_is_strictly_stronger :
  ~cache_origin_protected choice_pred retention_nl mixed_bit_specs(fun _=>0)frame_world unprotected_cache_body(hopt(freeze duplicate_origin)).
Proof.
  intro Origin; apply Forall_inv in Origin; destruct Origin as[p[Sub[R Protect]]].
  apply(@unprotected_cache_address 2 ltac:(right; reflexivity)),Protect.
  apply(@resource_storage_footprint choice_pred(fun _=>0)choice_cell(wmem frame_world)p R); reflexivity.
Qed.
Definition cleared_cache_residual := with_heaps duplicate_origin(h(freeze duplicate_origin))[].
Example cleared_cache_needs_no_call_protection :
  cache_origin_protected choice_pred retention_nl mixed_bit_specs(fun _=>0)frame_world unprotected_cache_body
    (surviving_cache no_solver duplicate_selected cleared_cache_residual).
Proof. constructor. Qed.
Definition clearing_attempt := consume_mixed_tagged choice_pred retention_nl(fun _ _=>false)no_solver(fun _=>true)83
  duplicate_origin(HNL 0[]QEmp)PlanAtom[](fun _ out ll=>(Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition clearing_log := Eval cbv in snd clearing_attempt.
Example nl_consumption_really_clears_the_unprotected_caches : clearing_attempt=(true,clearing_log) /\length clearing_log=2.
Proof. split; reflexivity. Qed.
Lemma clearing_log_valid : log_valid choice_pred retention_nl clearing_log.
Proof.
  constructor.
  - intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]. split; [exact I|intros a F; contradiction].
  - constructor; [|constructor]. intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]. split; [exact I|intros a F; contradiction].
Qed.
Definition coverage_example_config : loop_configuration := fun _ s=>LoopConfig(fun _=>true)(fun _=>true)
  (select_havoc no_solver s(mixed_tree_write_hints mixed_scoped_frame_body))choose_pair.
Example coverage_check_accepts_the_surviving_duplicates :
  origin_coverageb no_solver coverage_example_config 0 duplicate_origin mixed_scoped_frame_body duplicate_origin=true.
Proof. reflexivity. Qed.
Definition stale_cache_residual := with_heaps duplicate_origin[][Storage(Cell(Lit 1)0(Some(Lit 7)))].
Example coverage_check_rejects_a_surviving_written_cache :
  origin_coverageb no_solver coverage_example_config 0 duplicate_origin mixed_scoped_frame_body stale_cache_residual=false.
Proof. reflexivity. Qed.
