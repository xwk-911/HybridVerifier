From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall TemplateCall SourceCall ProgramExec StorageShape
  HybridEffects DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects
  MixedAssertions MixedTemplateCall MixedProgram MixedTree MixedPreconditions MixedEffects.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates ReadSourceAssertions TaggedSourceTree PartitionedSourceProgram PartitionedSourceTemplateCall TaggedSourceLoopPrefixes.
From HybridQCP Require Import PartitionedSourcePreconditions PartitionedSourceEffects.
(* The full mixed tree retains nested loops, local allocation/release, rewrites
   and calls. This is an effect relation on actual executions, not a verifier. *)
Inductive tagged_tree_effect_run pred nl specs (impl:function_semantics)rho : world->tagged_statement->world->list structured_event->Prop :=
  | TTE_program w p after events : partitioned_effect_run pred nl specs impl rho w p after events ->
      tagged_tree_effect_run pred nl specs impl rho w(TProgram p)after(map Existing events)
  | TTE_sequence w middle after a b ea eb : tagged_tree_effect_run pred nl specs impl rho w a middle ea ->
      tagged_tree_effect_run pred nl specs impl rho middle b after eb ->
      tagged_tree_effect_run pred nl specs impl rho w(TSequence a b)after(ea++eb)
  | TTE_true w after g a b v events : cevaluates rho w g v ->v<>0 ->tagged_tree_effect_run pred nl specs impl rho w a after events ->
      tagged_tree_effect_run pred nl specs impl rho w(TConditional g a b)after events
  | TTE_false w after g a b events : cevaluates rho w g 0 ->tagged_tree_effect_run pred nl specs impl rho w b after events ->
      tagged_tree_effect_run pred nl specs impl rho w(TConditional g a b)after events
  | TTE_local w entered middle after loc x T body address events : concrete_declare w x T address entered ->
      tagged_tree_effect_run pred nl specs impl rho entered body middle events ->concrete_leave middle address T(wenv w)after ->
      tagged_tree_effect_run pred nl specs impl rho w(TLocal loc x T body)after(Allocated address T::events++[Released address])
  | TTE_while_false w loc inv g body : cevaluates rho w g 0 ->tagged_tree_effect_run pred nl specs impl rho w(TWhile loc inv g body)w[]
  | TTE_while_true w middle after loc inv g body v ea eb : cevaluates rho w g v ->v<>0 ->
      tagged_tree_effect_run pred nl specs impl rho w body middle ea ->tagged_tree_effect_run pred nl specs impl rho middle(TWhile loc inv g body)after eb ->
      tagged_tree_effect_run pred nl specs impl rho w(TWhile loc inv g body)after(ea++eb)
  | TTE_rewrite w loc lhs rhs select upd :
      tagged_tree_effect_run pred nl specs impl rho w(TRewrite loc lhs rhs select upd)w[].
Lemma tagged_tree_effect_is_actual pred nl specs impl rho w p after events :
  tagged_tree_effect_run pred nl specs impl rho w p after events ->tagged_tree_runs impl rho w p after.
Proof.
  intro E; induction E.
  - apply TR_program; exact(@partitioned_effect_run_is_actual pred nl specs impl rho w p after events H).
  - eapply TR_sequence; eassumption.
  - eapply TR_true; eassumption.
  - eapply TR_false; eassumption.
  - eapply TR_local; eassumption.
  - apply TR_while_false; exact H.
  - eapply TR_while_true; eassumption.
  - constructor.
Qed.
Theorem tagged_tree_effects_preserve pred nl specs impl rho w p after events :
  tagged_tree_effect_run pred nl specs impl rho w p after events ->
  traced_frame(project_events events)w after /\traced_storage(project_events events)w after.
Proof.
  intro E; induction E.
  - rewrite project_existing; exact(partitioned_effects_preserve H).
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

Fixpoint tagged_tree_calls_ready pred nl specs impl rho w p : Prop := match p with
  | TProgram p=>partitioned_calls_ready pred nl specs impl rho w p
  | TSequence a b=>tagged_tree_calls_ready pred nl specs impl rho w a /\forall middle,
      tagged_tree_runs impl rho w a middle ->tagged_tree_calls_ready pred nl specs impl rho middle b
  | TConditional g a b=>forall v,cevaluates rho w g v ->
      (v<>0 ->tagged_tree_calls_ready pred nl specs impl rho w a) /\(v=0 ->tagged_tree_calls_ready pred nl specs impl rho w b)
  | TLocal _ x T body=>forall address entered,concrete_declare w x T address entered ->tagged_tree_calls_ready pred nl specs impl rho entered body
  | TWhile _ _ g body=>forall count reached,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho g w count reached ->
      forall v,cevaluates rho reached g v ->v<>0 ->tagged_tree_calls_ready pred nl specs impl rho reached body
  | TRewrite _ _ _ _ _=>True end.
Theorem actual_tagged_tree_run_has_effects pred nl specs impl rho w p after :
  (forall fn,source_declared_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  tagged_tree_runs impl rho w p after ->tagged_tree_calls_ready pred nl specs impl rho w p ->
  exists events,tagged_tree_effect_run pred nl specs impl rho w p after events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - destruct(@actual_partitioned_run_has_effects pred nl specs impl rho w p after Contracts H Ready)as[events E].
    exists(map Existing events); constructor; exact E.
  - destruct Ready as[Ra Rb]; destruct(IHRun1 Ra)as[ea Ea]; destruct(IHRun2(Rb _ Run1))as[eb Eb].
    exists(ea++eb); econstructor; eassumption.
  - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply TTE_true; eassumption.
  - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply TTE_false; eassumption.
  - destruct(IHRun(Ready address entered H))as[events E]; eexists; eapply TTE_local; eassumption.
  - exists[]; constructor; exact H.
  - destruct(IHRun1(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
    assert(tagged_tree_calls_ready pred nl specs impl rho middle(TWhile loc inv g body))as Tail.
    { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ).
      eapply body_prefix_prepend; eassumption. }
    destruct(IHRun2 Tail)as[eb Eb]; exists(ea++eb); eapply TTE_while_true; eassumption.
  - exists[]; constructor.
Qed.

Inductive tagged_tree_effect_prefix pred nl specs impl rho guard body initial : nat->world->list structured_event->Prop :=
  | TTEP_zero : tagged_tree_effect_prefix pred nl specs impl rho guard body initial 0 initial[]
  | TTEP_step count before after value ea eb : tagged_tree_effect_prefix pred nl specs impl rho guard body initial count before ea ->
      cevaluates rho before guard value ->value<>0 ->tagged_tree_effect_run pred nl specs impl rho before body after eb ->
      tagged_tree_effect_prefix pred nl specs impl rho guard body initial(S count)after(ea++eb).
Lemma tagged_tree_prefix_is_actual pred nl specs impl rho guard body initial count after events :
  tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after.
Proof. intro Prefix; induction Prefix; [constructor|]. eapply BP_step; [exact IHPrefix|exact H|exact H0|eapply tagged_tree_effect_is_actual; exact H1]. Qed.
Theorem tagged_tree_prefix_preserves pred nl specs impl rho guard body initial count after events :
  tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  traced_frame(project_events events)initial after /\traced_storage(project_events events)initial after.
Proof.
  intro Prefix; induction Prefix.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - rewrite project_events_app; destruct IHPrefix as[Fa Sa]; destruct(tagged_tree_effects_preserve H1)as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
Qed.
Theorem actual_tagged_tree_prefix_has_effects pred nl specs impl rho guard body initial count after loc inv :
  (forall fn,source_declared_contract pred nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  tagged_tree_calls_ready pred nl specs impl rho initial(TWhile loc inv guard body) ->
  body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard initial count after ->
  exists events,tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events.
Proof.
  intros Contracts Ready Prefix; induction Prefix; [exists[]; constructor|].
  destruct IHPrefix as[ea Ea].
  destruct(@actual_tagged_tree_run_has_effects pred nl specs impl rho before body after Contracts H1(Ready count before Prefix value H H0))as[eb Eb].
  exists(ea++eb); eapply TTEP_step; eassumption.
Qed.

Lemma tagged_tree_calls_ready_agree p : forall pred nl specs impl rho rho' w,
  agree_on(tagged_tree_vars specs p)rho rho' ->tagged_tree_calls_ready pred nl specs impl rho w p ->
  tagged_tree_calls_ready pred nl specs impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl specs impl rho rho' w Agree Ready; cbn in Agree,Ready|-*.
  - eapply partitioned_calls_ready_agree; eassumption.
  - destruct Ready as[A B]; split.
    + eapply IHa; [intros z H; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; eapply IHb; [intros z H; apply Agree,in_or_app; auto|apply B].
      eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Agree,in_or_app; auto].
  - intros v Eval; assert(cevaluates rho w g v)as E.
    { eapply cevaluates_agree; [|exact Eval]. intros z H; symmetry; apply Agree; repeat rewrite in_app_iff; auto. }
    destruct(Ready v E)as[A B]; split; intro Enabled; [eapply IHa|eapply IHb];
      try(intros z H; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - intros address entered Decl; eapply IH; [exact Agree|apply Ready with(address:=address); exact Decl].
  - intros count reached Prefix v Eval NZ.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(tagged_tree_vars specs body)rho rho')as Ab by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    apply(IH pred nl specs impl rho rho' reached Ab).
    refine(Ready count reached _ v _ NZ).
    + eapply body_prefix_agree; [|intros z H; symmetry; apply Ag,H|exact Prefix].
      intros before after Run; eapply(@tagged_tree_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Ab,H].
    + eapply cevaluates_agree; [intros z H; symmetry; apply Ag,H|exact Eval].
  - exact I.
Qed.

Definition tagged_tree_ready_safe pred nl specs impl body rho w :=
 tagged_tree_safe impl rho w body /\tagged_tree_calls_ready pred nl specs impl rho w body.
Lemma tagged_tree_ready_safe_agrees pred nl specs impl body :
 body_agrees(tagged_tree_vars specs body)(tagged_tree_ready_safe pred nl specs impl body)
 (fun rho w after=>tagged_tree_runs impl rho w body after).
Proof.
 split.
 - intros rho rho' w Agree[Safe Ready]; split.
   + eapply tagged_tree_safe_agree; eassumption.
   + eapply tagged_tree_calls_ready_agree; eassumption.
 - intros rho rho' w after Agree Run; eapply tagged_tree_runs_agree; eassumption.
Qed.
Theorem partitioned_program_ready_body fuel canonical table nl impl cert check wu cu specs code p demand checker :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q)
 (tagged_tree_vars specs(TProgram p))
 (tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl(TProgram p))
 (fun rho w after=>tagged_tree_runs impl rho w(TProgram p)after).
Proof.
 intros Interfaces s w rho n log Q final Model Wf Bound Bp Fin Keep Run Valid.
 destruct(@exec_partitioned_program_sound fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bound Bp Keep Run Valid)as[Safe All].
 split.
 - split; [exact Safe|].
   exact(@exec_partitioned_calls_ready fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
   Interfaces Model Wf Bound Bp Keep Run Valid).
 - intros after Actual; inversion Actual; subst; apply All; assumption.
Qed.
