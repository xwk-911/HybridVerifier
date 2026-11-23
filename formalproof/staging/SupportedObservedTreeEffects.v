From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall TemplateCall SourceCall ProgramExec StorageShape
  HybridEffects DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects
  MixedAssertions MixedTemplateCall MixedProgram MixedTree MixedPreconditions MixedEffects.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates ReadSourceAssertions TaggedSourceTree PartitionedSourceProgram PartitionedSourceTemplateCall TaggedSourceLoopPrefixes.
From HybridQCP Require Import PartitionedSourcePreconditions PartitionedSourceEffects.
From HybridQCP Require Import ObservedSupportedCallFrame.
From HybridQCPWork Require Import SupportedObservedEffects.
(* The full mixed tree retains nested loops, local allocation/release, rewrites
   and calls. This is an effect relation on actual executions, not a verifier. *)
Inductive supported_tree_effect_run pred nl demand pre (impl:function_semantics)rho : world->tagged_statement->world->list structured_event->Prop :=
  | STE_program w p after events : supported_effect_run pred nl demand pre impl rho w p after events ->
      supported_tree_effect_run pred nl demand pre impl rho w(TProgram p)after(map Existing events)
  | STE_sequence w middle after a b ea eb : supported_tree_effect_run pred nl demand pre impl rho w a middle ea ->
      supported_tree_effect_run pred nl demand pre impl rho middle b after eb ->
      supported_tree_effect_run pred nl demand pre impl rho w(TSequence a b)after(ea++eb)
  | STE_true w after g a b v events : cevaluates rho w g v ->v<>0 ->supported_tree_effect_run pred nl demand pre impl rho w a after events ->
      supported_tree_effect_run pred nl demand pre impl rho w(TConditional g a b)after events
  | STE_false w after g a b events : cevaluates rho w g 0 ->supported_tree_effect_run pred nl demand pre impl rho w b after events ->
      supported_tree_effect_run pred nl demand pre impl rho w(TConditional g a b)after events
  | STE_local w entered middle after loc x T body address events : concrete_declare w x T address entered ->
      supported_tree_effect_run pred nl demand pre impl rho entered body middle events ->concrete_leave middle address T(wenv w)after ->
      supported_tree_effect_run pred nl demand pre impl rho w(TLocal loc x T body)after(Allocated address T::events++[Released address])
  | STE_while_false w loc inv g body : cevaluates rho w g 0 ->supported_tree_effect_run pred nl demand pre impl rho w(TWhile loc inv g body)w[]
  | STE_while_true w middle after loc inv g body v ea eb : cevaluates rho w g v ->v<>0 ->
      supported_tree_effect_run pred nl demand pre impl rho w body middle ea ->supported_tree_effect_run pred nl demand pre impl rho middle(TWhile loc inv g body)after eb ->
      supported_tree_effect_run pred nl demand pre impl rho w(TWhile loc inv g body)after(ea++eb)
  | STE_rewrite w loc lhs rhs select upd :
      supported_tree_effect_run pred nl demand pre impl rho w(TRewrite loc lhs rhs select upd)w[].
Lemma supported_tree_effect_is_actual pred nl demand pre impl rho w p after events :
  supported_tree_effect_run pred nl demand pre impl rho w p after events ->tagged_tree_runs impl rho w p after.
Proof.
  intro E; induction E.
  - apply TR_program; exact(@supported_effect_is_actual pred nl demand pre impl rho w p after events H).
  - eapply TR_sequence; eassumption.
  - eapply TR_true; eassumption.
  - eapply TR_false; eassumption.
  - eapply TR_local; eassumption.
  - apply TR_while_false; exact H.
  - eapply TR_while_true; eassumption.
  - constructor.
Qed.
Theorem supported_tree_effects_preserve pred nl demand pre impl rho w p after events :
  supported_tree_effect_run pred nl demand pre impl rho w p after events ->
  traced_frame(project_events events)w after /\traced_storage(project_events events)w after.
Proof.
  intro E; induction E.
  - rewrite project_existing; exact(supported_effects_preserve H).
  - rewrite project_events_app; destruct IHE1 as[Fa Sa]; destruct IHE2 as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
  - exact IHE.
  - exact IHE.
  - cbn[project_events flat_map event_projection]; rewrite flat_map_app; cbn[flat_map event_projection].
    destruct IHE as[Frame Shape]; split.
    + constructor; [inversion H0; reflexivity|].
      apply(@memory_preserved_trans [] (project_events events++[release_marker address])w entered after).
      * eapply declared_memory_preserved; exact H.
      * eapply memory_preserved_trans; [exact(traced_memory Frame)|eapply released_memory_preserved; exact H0].
    + apply(@traced_storage_trans [] (project_events events++[release_marker address])w entered after).
      * eapply declared_storage_preserved; exact H.
      * eapply traced_storage_trans; [exact Shape|eapply released_storage_preserved; exact H0].
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - rewrite project_events_app; destruct IHE1 as[Fa Sa]; destruct IHE2 as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
Qed.

Fixpoint supported_tree_calls_ready pred nl demand pre impl rho w p : Prop := match p with
  | TProgram p=>supported_program_calls_ready pred nl demand pre impl rho w p
  | TSequence a b=>supported_tree_calls_ready pred nl demand pre impl rho w a /\forall middle,
      tagged_tree_runs impl rho w a middle ->supported_tree_calls_ready pred nl demand pre impl rho middle b
  | TConditional g a b=>forall v,cevaluates rho w g v ->
      (v<>0 ->supported_tree_calls_ready pred nl demand pre impl rho w a) /\(v=0 ->supported_tree_calls_ready pred nl demand pre impl rho w b)
  | TLocal _ x T body=>forall address entered,concrete_declare w x T address entered ->supported_tree_calls_ready pred nl demand pre impl rho entered body
  | TWhile _ _ g body=>forall count reached,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho g w count reached ->
      forall v,cevaluates rho reached g v ->v<>0 ->supported_tree_calls_ready pred nl demand pre impl rho reached body
  | TRewrite _ _ _ _ _=>True end.
Theorem actual_supported_tree_run_has_effects pred nl demand pre post impl rho w p after :
  (forall fn,observed_supported_partial_contract pred nl demand impl fn(pre fn)(post fn)) ->
  tagged_tree_runs impl rho w p after ->supported_tree_calls_ready pred nl demand pre impl rho w p ->
  exists events,supported_tree_effect_run pred nl demand pre impl rho w p after events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - destruct(@actual_supported_program_has_effects pred nl demand pre post impl rho w p after Contracts H Ready)as[events E].
    exists(map Existing events); constructor; exact E.
  - destruct Ready as[Ra Rb]; destruct(IHRun1 Ra)as[ea Ea]; destruct(IHRun2(Rb _ Run1))as[eb Eb].
    exists(ea++eb); econstructor; eassumption.
  - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply STE_true; eassumption.
  - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply STE_false; eassumption.
  - destruct(IHRun(Ready address entered H))as[events E]; eexists; eapply STE_local; eassumption.
  - exists[]; constructor; exact H.
  - destruct(IHRun1(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
    assert(supported_tree_calls_ready pred nl demand pre impl rho middle(TWhile loc inv g body))as Tail.
    { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ).
      eapply body_prefix_prepend; eassumption. }
    destruct(IHRun2 Tail)as[eb Eb]; exists(ea++eb); eapply STE_while_true; eassumption.
  - exists[]; constructor.
Qed.

Inductive supported_tree_effect_prefix pred nl demand pre impl rho guard body initial : nat->world->list structured_event->Prop :=
  | STEP_zero : supported_tree_effect_prefix pred nl demand pre impl rho guard body initial 0 initial[]
  | STEP_step count before after value ea eb : supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count before ea ->
      cevaluates rho before guard value ->value<>0 ->supported_tree_effect_run pred nl demand pre impl rho before body after eb ->
      supported_tree_effect_prefix pred nl demand pre impl rho guard body initial(S count)after(ea++eb).
Lemma supported_tree_prefix_is_actual pred nl demand pre impl rho guard body initial count after events :
  supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events ->
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after.
Proof. intro Prefix; induction Prefix; [constructor|]. eapply BP_step; [exact IHPrefix|exact H|exact H0|eapply supported_tree_effect_is_actual; exact H1]. Qed.
Theorem supported_tree_prefix_preserves pred nl demand pre impl rho guard body initial count after events :
  supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events ->
  traced_frame(project_events events)initial after /\traced_storage(project_events events)initial after.
Proof.
  intro Prefix; induction Prefix.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - rewrite project_events_app; destruct IHPrefix as[Fa Sa]; destruct(supported_tree_effects_preserve H1)as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
Qed.
Theorem actual_supported_tree_prefix_has_effects pred nl demand pre post impl rho guard body initial count after loc inv :
  (forall fn,observed_supported_partial_contract pred nl demand impl fn(pre fn)(post fn)) ->
  supported_tree_calls_ready pred nl demand pre impl rho initial(TWhile loc inv guard body) ->
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after ->
  exists events,supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events.
Proof.
  intros Contracts Ready Prefix; induction Prefix; [exists[]; constructor|].
  destruct IHPrefix as[ea Ea].
  destruct(@actual_supported_tree_run_has_effects pred nl demand pre post impl rho before body after Contracts H1(Ready count before Prefix value H H0))as[eb Eb].
  exists(ea++eb); eapply STEP_step; eassumption.
Qed.

