From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport MemoryFrame WriteCPS AssignmentCPS ProgramExec StorageShape HybridContracts HybridProgram
  HybridEffects Havoc HavocExit TracedLoopExit DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  SourceExamples StorageExamples PrecisionExample HybridTemplateExamples HybridProgramExamples FramedLoopExamples FootprintExamples.
Import ListNotations.
Definition outer_alloc := allocated_world frame_world 3 0 3.
Definition inner_alloc := allocated_world outer_alloc 3 0 4.
Definition inner_clean := released_world inner_alloc 4(wenv outer_alloc).
Definition outer_clean := released_world inner_clean 3(wenv frame_world).
Definition scoped_frame_after := written_world outer_clean 1 0 0.
Definition scoped_frame_body := SSequence(SLocal 31 3 0(SLocal 32 3 0(SProgram PSkip)))(SProgram local_body).
Definition scoped_events := [Allocated 3 0;Allocated 4 0;Released 4;Released 3;Existing(Wrote 1)].
Lemma actual_scoped_frame_effect : structured_effect_run choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  frame_world scoped_frame_body scoped_frame_after scoped_events.
Proof.
  change(structured_effect_run choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    frame_world scoped_frame_body scoped_frame_after
    ([Allocated 3 0;Allocated 4 0;Released 4;Released 3]++[Existing(Wrote 1)])).
  eapply SE_sequence with(middle:=outer_clean).
  - eapply SE_local with(address:=3)(entered:=outer_alloc)(middle:=inner_clean)(events:=[Allocated 4 0;Released 4]).
    + constructor; split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
    + eapply SE_local with(address:=4)(entered:=inner_alloc)(middle:=inner_alloc)(events:=[]).
      * constructor; split; [discriminate|]. split; [reflexivity|intros[[Eq|Eq]|Eq]; discriminate].
      * apply SE_program with(events:=[]); constructor.
      * econstructor; [right; reflexivity|discriminate|reflexivity].
    + econstructor; [split; [left; right; reflexivity|discriminate]|discriminate|reflexivity].
  - apply SE_program with(events:=[Wrote 1]); econstructor.
    + constructor; reflexivity.
    + constructor; constructor.
    + econstructor; [split; [split; [left; left; left; reflexivity|discriminate]|discriminate]|discriminate|reflexivity].
Qed.
Lemma actual_scoped_frame_prefix : structured_effect_prefix choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  local_guard scoped_frame_body frame_world 1 scoped_frame_after scoped_events.
Proof.
  change(structured_effect_prefix choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard scoped_frame_body frame_world 1 scoped_frame_after([]++scoped_events)).
  eapply SEP_step with(value:=7); [constructor| |discriminate|exact actual_scoped_frame_effect].
  constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
Qed.
Definition select_first r := match r with Storage(Cell(Lit 1)_ _)=>true|_=>false end.
Lemma scoped_frame_footprints : trace_scoped_heap select_first choice_pred(fun _=>0)(project_events scoped_events)
  (h(freeze frame_state))(wmem frame_world)(union_perm one two).
Proof.
  exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|]. split.
  - split; [exact A_one|]. repeat constructor; cbn; congruence.
  - exists two,(fun _=>False); split; [intros a _ F; contradiction|]. split; [intro a; cbn; tauto|]. split.
    + split; [right; exact B_two|]. intros a Eq; unfold two in Eq; subst a; repeat constructor; cbn; congruence.
    + intros a F; contradiction.
Qed.
Theorem private_predicate_frame_has_a_real_havoc_model :
  seed_realizes choice_pred parameter_nl(fun _=>0)0(fst(loop_seed(fun _=>true)select_first frame_state 0))
    (snd(loop_seed(fun _=>true)select_first frame_state 0))scoped_frame_after.
Proof.
  eapply(@structured_seed_from_footprints choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard scoped_frame_body frame_world 1 scoped_frame_after scoped_events frame_state 0(fun _=>true)select_first(union_perm one two)).
  - exact choice_local.
  - exact actual_scoped_frame_prefix.
  - exact frame_model.
  - intros z H; contradiction.
  - intros a H; exact H.
  - exact scoped_frame_footprints.
Qed.
Definition Bcache := Storage choice_cell.
Definition duplicate_caches := [Bcache;Bcache].
Lemma duplicate_cache_witnesses r : In r duplicate_caches ->exists p,subperm p(wperm frame_world) /\
  resource_meaning choice_pred(fun _=>0)r(wmem frame_world)p /\forall a,p a ->events_preserve(project_events scoped_events)a.
Proof.
  intro Member; assert(r=Bcache)as->by(destruct Member as[<-|[<-|[]]]; reflexivity).
  exists two; split; [intros a H; right; exact H|]. split; [exact B_two|].
  intros a Eq; unfold two in Eq; subst a; repeat constructor; cbn; congruence.
Qed.
Theorem duplicate_caches_can_overlap_the_ordinary_predicate :
  Forall(fun r=>holds_in(resource_meaning choice_pred(fun _=>0)r)scoped_frame_after)duplicate_caches.
Proof.
  eapply structured_cache_from_footprints; [exact choice_local|exact actual_scoped_frame_prefix|exact duplicate_cache_witnesses].
Qed.
Theorem value_changes_but_private_resource_survives :
  wmem scoped_frame_after 1=Some(0,Some 0) /\wmem scoped_frame_after 2=Some(0,Some 9) /\
  wmem scoped_frame_after 3=None /\wmem scoped_frame_after 4=None /\wenv scoped_frame_after=wenv frame_world.
Proof. repeat split; reflexivity. Qed.

(* A freed local cannot become a legitimate unknown initialized slot simply
   by havocing its old value. This catches an unsound projection of release
   to an ordinary scalar write, whose storage-shape effect is True. *)
Theorem released_local_is_not_a_havoc_candidate : ~events_preserve_storage(project_events scoped_events)3.
Proof. apply released_slot_is_not_shape_protected; right; right; right; left; reflexivity. Qed.
Theorem released_local_has_no_storage_shape : forall initialized,~storage_shape initialized scoped_frame_after 3 0.
Proof. intros init[Own[N Shape]]; destruct init; destruct Shape as[v Value]; discriminate. Qed.
Theorem scalar_write_projection_would_be_wrong :
  events_preserve_storage[Wrote 3]3 /\~traced_storage[Wrote 3]outer_alloc outer_clean.
Proof.
  split; [constructor; [exact I|constructor]|]. intro Preserve.
  assert(storage_shape false outer_alloc 3 0)as Before.
  { split; [right; reflexivity|]. split; [discriminate|exists None; reflexivity]. }
  destruct(Preserve 3 0 false ltac:(constructor; [exact I|constructor])Before)as[Own[N[v Value]]]; discriminate.
Qed.

Definition cached_frame_state := State(Snapshot true[](h(freeze frame_state))duplicate_caches(gamma(freeze frame_state))[]) [].
Lemma cached_frame_model : models choice_pred parameter_nl(fun _=>0)cached_frame_state frame_world.
Proof.
  destruct frame_model as[Heap[Opt[Env[Path NL]]]]; split; [exact Heap|]. split.
  - constructor.
    + exists two; split; [intros a H; right; exact H|exact B_two].
    + constructor; [exists two; split; [intros a H; right; exact H|exact B_two]|constructor].
  - split; [exact Env|]. split; constructor.
Qed.
Lemma cached_residual : symbolic_models choice_pred(fun _=>0)(freeze cached_frame_state)(transfer frame_world(fun _=>False)).
Proof.
  destruct cached_frame_model as[[p[Sub Heap]][Opt[Env[Path NL]]]]; split.
  - exists p; split; [intros a Own; split; [exact(Sub a Own)|tauto]|exact Heap].
  - split.
    + apply Forall_forall; intros r Member; apply Forall_forall with(x:=r)in Opt; [|exact Member].
      destruct Opt as[q[Sq R]]; exists q; split; [intros a Own; split; [exact(Sq a Own)|tauto]|exact R].
    + split; assumption.
Qed.
Theorem cached_exit_resource_obligation_is_discharged check :
  exit_resource_scope choice_pred parameter_nl(fun _=>0)(fun _=>0)check select_first cached_frame_state local_invariant scoped_frame_after.
Proof.
  eapply(@structured_exit_scope_from_footprints choice_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)(fun _=>0)
    check select_first cached_frame_state local_invariant local_guard scoped_frame_body frame_world(fun _=>False)1 scoped_frame_after scoped_events(union_perm one two)).
  - exact choice_local.
  - exact actual_scoped_frame_prefix.
  - exact cached_residual.
  - intros a H; exact H.
  - exact scoped_frame_footprints.
  - intros r Member; apply filter_In in Member as[Member Kept]; exact(duplicate_cache_witnesses r Member).
  - intros pc Sub[NL Emp]a Own Other; exact(Emp a Own).
Qed.
Theorem stale_value_cache_cannot_survive_the_write :
  ~holds_in(resource_meaning choice_pred(fun _=>0)(Storage first_cell))scoped_frame_after.
Proof. intros[p[Sub[N[Value Foot]]]]; discriminate. Qed.
