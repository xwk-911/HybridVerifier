From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall TemplateCall SourceCall ProgramExec StorageShape
  HybridEffects DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects
  MixedAssertions MixedTemplateCall MixedProgram MixedTree MixedPreconditions MixedEffects.
Import ListNotations.
Set Implicit Arguments.

(* The full mixed tree retains nested loops, local allocation/release, rewrites
   and calls. This is an effect relation on actual executions, not a verifier. *)
Inductive mixed_tree_effect_run pred nl specs (impl:function_semantics)rho : world->mixed_statement->world->list structured_event->Prop :=
  | MTE_program w p after events : mixed_effect_run pred nl specs impl rho w p after events ->
      mixed_tree_effect_run pred nl specs impl rho w(MProgram p)after(map Existing events)
  | MTE_sequence w middle after a b ea eb : mixed_tree_effect_run pred nl specs impl rho w a middle ea ->
      mixed_tree_effect_run pred nl specs impl rho middle b after eb ->
      mixed_tree_effect_run pred nl specs impl rho w(MSequence a b)after(ea++eb)
  | MTE_true w after g a b v events : cevaluates rho w g v ->v<>0 ->mixed_tree_effect_run pred nl specs impl rho w a after events ->
      mixed_tree_effect_run pred nl specs impl rho w(MConditional g a b)after events
  | MTE_false w after g a b events : cevaluates rho w g 0 ->mixed_tree_effect_run pred nl specs impl rho w b after events ->
      mixed_tree_effect_run pred nl specs impl rho w(MConditional g a b)after events
  | MTE_local w entered middle after loc x T body address events : concrete_declare w x T address entered ->
      mixed_tree_effect_run pred nl specs impl rho entered body middle events ->concrete_leave middle address T(wenv w)after ->
      mixed_tree_effect_run pred nl specs impl rho w(MLocal loc x T body)after(Allocated address T::events++[Released address])
  | MTE_while_false w loc inv g body : cevaluates rho w g 0 ->mixed_tree_effect_run pred nl specs impl rho w(MWhile loc inv g body)w[]
  | MTE_while_true w middle after loc inv g body v ea eb : cevaluates rho w g v ->v<>0 ->
      mixed_tree_effect_run pred nl specs impl rho w body middle ea ->mixed_tree_effect_run pred nl specs impl rho middle(MWhile loc inv g body)after eb ->
      mixed_tree_effect_run pred nl specs impl rho w(MWhile loc inv g body)after(ea++eb)
  | MTE_rewrite w loc lhs rhs select upd :
      mixed_tree_effect_run pred nl specs impl rho w(MRewrite loc lhs rhs select upd)w[].
Lemma mixed_tree_effect_is_actual pred nl specs impl rho w p after events :
  mixed_tree_effect_run pred nl specs impl rho w p after events ->mixed_tree_runs impl rho w p after.
Proof.
  intro E; induction E.
  - apply MR_program; exact(@mixed_effect_run_is_actual pred nl specs impl rho w p after events H).
  - eapply MR_sequence; eassumption.
  - eapply MR_true; eassumption.
  - eapply MR_false; eassumption.
  - eapply MR_local; eassumption.
  - apply MR_while_false; exact H.
  - eapply MR_while_true; eassumption.
  - constructor.
Qed.
Theorem mixed_tree_effects_preserve pred nl specs impl rho w p after events :
  mixed_tree_effect_run pred nl specs impl rho w p after events ->
  traced_frame(project_events events)w after /\traced_storage(project_events events)w after.
Proof.
  intro E; induction E.
  - rewrite project_existing; exact(mixed_effects_preserve H).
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

Fixpoint mixed_tree_calls_ready pred nl specs impl rho w p : Prop := match p with
  | MProgram p=>mixed_calls_ready pred nl specs impl rho w p
  | MSequence a b=>mixed_tree_calls_ready pred nl specs impl rho w a /\forall middle,
      mixed_tree_runs impl rho w a middle ->mixed_tree_calls_ready pred nl specs impl rho middle b
  | MConditional g a b=>forall v,cevaluates rho w g v ->
      (v<>0 ->mixed_tree_calls_ready pred nl specs impl rho w a) /\(v=0 ->mixed_tree_calls_ready pred nl specs impl rho w b)
  | MLocal _ x T body=>forall address entered,concrete_declare w x T address entered ->mixed_tree_calls_ready pred nl specs impl rho entered body
  | MWhile _ _ g body=>forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho g w count reached ->
      forall v,cevaluates rho reached g v ->v<>0 ->mixed_tree_calls_ready pred nl specs impl rho reached body
  | MRewrite _ _ _ _ _=>True end.
Theorem actual_mixed_tree_run_has_effects pred nl specs impl rho w p after :
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  mixed_tree_runs impl rho w p after ->mixed_tree_calls_ready pred nl specs impl rho w p ->
  exists events,mixed_tree_effect_run pred nl specs impl rho w p after events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - destruct(@actual_mixed_run_has_effects pred nl specs impl rho w p after Contracts H Ready)as[events E].
    exists(map Existing events); constructor; exact E.
  - destruct Ready as[Ra Rb]; destruct(IHRun1 Ra)as[ea Ea]; destruct(IHRun2(Rb _ Run1))as[eb Eb].
    exists(ea++eb); econstructor; eassumption.
  - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply MTE_true; eassumption.
  - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply MTE_false; eassumption.
  - destruct(IHRun(Ready address entered H))as[events E]; eexists; eapply MTE_local; eassumption.
  - exists[]; constructor; exact H.
  - destruct(IHRun1(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
    assert(mixed_tree_calls_ready pred nl specs impl rho middle(MWhile loc inv g body))as Tail.
    { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ).
      eapply body_prefix_prepend; eassumption. }
    destruct(IHRun2 Tail)as[eb Eb]; exists(ea++eb); eapply MTE_while_true; eassumption.
  - exists[]; constructor.
Qed.

Inductive mixed_tree_effect_prefix pred nl specs impl rho guard body initial : nat->world->list structured_event->Prop :=
  | MTEP_zero : mixed_tree_effect_prefix pred nl specs impl rho guard body initial 0 initial[]
  | MTEP_step count before after value ea eb : mixed_tree_effect_prefix pred nl specs impl rho guard body initial count before ea ->
      cevaluates rho before guard value ->value<>0 ->mixed_tree_effect_run pred nl specs impl rho before body after eb ->
      mixed_tree_effect_prefix pred nl specs impl rho guard body initial(S count)after(ea++eb).
Lemma mixed_tree_prefix_is_actual pred nl specs impl rho guard body initial count after events :
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count after.
Proof. intro Prefix; induction Prefix; [constructor|]. eapply BP_step; [exact IHPrefix|exact H|exact H0|eapply mixed_tree_effect_is_actual; exact H1]. Qed.
Theorem mixed_tree_prefix_preserves pred nl specs impl rho guard body initial count after events :
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  traced_frame(project_events events)initial after /\traced_storage(project_events events)initial after.
Proof.
  intro Prefix; induction Prefix.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - rewrite project_events_app; destruct IHPrefix as[Fa Sa]; destruct(mixed_tree_effects_preserve H1)as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
Qed.
Theorem actual_mixed_tree_prefix_has_effects pred nl specs impl rho guard body initial count after loc inv :
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  mixed_tree_calls_ready pred nl specs impl rho initial(MWhile loc inv guard body) ->
  body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count after ->
  exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events.
Proof.
  intros Contracts Ready Prefix; induction Prefix; [exists[]; constructor|].
  destruct IHPrefix as[ea Ea].
  destruct(@actual_mixed_tree_run_has_effects pred nl specs impl rho before body after Contracts H1(Ready count before Prefix value H H0))as[eb Eb].
  exists(ea++eb); eapply MTEP_step; eassumption.
Qed.

Lemma mixed_tree_calls_ready_agree p : forall pred nl specs impl rho rho' w,
  agree_on(mixed_tree_vars specs p)rho rho' ->mixed_tree_calls_ready pred nl specs impl rho w p ->
  mixed_tree_calls_ready pred nl specs impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl specs impl rho rho' w Agree Ready; cbn in Agree,Ready|-*.
  - eapply mixed_calls_ready_agree; eassumption.
  - destruct Ready as[A B]; split.
    + eapply IHa; [intros z H; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; eapply IHb; [intros z H; apply Agree,in_or_app; auto|apply B].
      eapply(@mixed_tree_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Agree,in_or_app; auto].
  - intros v Eval; assert(cevaluates rho w g v)as E.
    { eapply cevaluates_agree; [|exact Eval]. intros z H; symmetry; apply Agree; repeat rewrite in_app_iff; auto. }
    destruct(Ready v E)as[A B]; split; intro Enabled; [eapply IHa|eapply IHb];
      try(intros z H; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - intros address entered Decl; eapply IH; [exact Agree|apply Ready with(address:=address); exact Decl].
  - intros count reached Prefix v Eval NZ.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(mixed_tree_vars specs body)rho rho')as Ab by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    apply(IH pred nl specs impl rho rho' reached Ab).
    refine(Ready count reached _ v _ NZ).
    + eapply body_prefix_agree; [|intros z H; symmetry; apply Ag,H|exact Prefix].
      intros before after Run; eapply(@mixed_tree_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Ab,H].
    + eapply cevaluates_agree; [intros z H; symmetry; apply Ag,H|exact Eval].
  - exact I.
Qed.
