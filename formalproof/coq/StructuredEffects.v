From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridProgram HybridPreconditions HybridEffects
  DeclarationCPS ScopeExitCPS LoopBodyInterface RecursiveLoopPrefixes StructuredProgram.
Import ListNotations.
Set Implicit Arguments.

(* Allocation is fresh against concrete memory and permissions. Release is
   NOT a scalar write: it destroys the slot's storage shape as well as value.
   The projection below reuses the already-proved memory-frame algebra; a
   projected release marker is not an invocation of an external function. *)
Inductive structured_event := Existing(e:memory_event) | Allocated(a T:nat) | Released(a:nat).
Definition release_marker a := Called false(fun b=>b=a)(fun _=>False).
Definition event_projection e := match e with Existing e=>[e]|Allocated _ _=>[]|Released a=>[release_marker a]end.
Definition project_events events := flat_map event_projection events.
Lemma project_events_app a b : project_events(a++b)=project_events a++project_events b.
Proof. apply flat_map_app. Qed.
Lemma project_existing events : project_events(map Existing events)=events.
Proof. induction events as[|e events IH]; [reflexivity|]. change(e::project_events(map Existing events)=e::events); rewrite IH; reflexivity. Qed.
Definition memory_preserved events before after := forall a,wperm before a ->events_preserve events a ->
  wperm after a /\wmem before a=wmem after a.
Lemma memory_preserved_trans ea eb before middle after :
  memory_preserved ea before middle ->memory_preserved eb middle after ->memory_preserved(ea++eb)before after.
Proof.
  intros A B a Own Away; apply Forall_app in Away as[AwayA AwayB].
  destruct(A a Own AwayA)as[O1 M1]; destruct(B a O1 AwayB)as[O2 M2]; split; [exact O2|congruence].
Qed.
Lemma declared_memory_preserved before x T a entered : concrete_declare before x T a entered ->memory_preserved [] before entered.
Proof.
  intro Decl; inversion Decl; subst; intros b Own Away; destruct H as[N[Absent Fresh]].
  assert(b<>a)as Ne by(intro Eq; subst b; exact(Fresh Own)).
  split; [left; exact Own|]. cbn; unfold allocated_memory; destruct(Nat.eq_dec b a); congruence.
Qed.
Lemma declared_storage_preserved before x T a entered : concrete_declare before x T a entered ->traced_storage [] before entered.
Proof.
  intro Decl; intros b U init Away[Own[N Shape]].
  destruct(@declared_memory_preserved before x T a entered Decl b Own (Forall_nil _))as[O M].
  split; [exact O|]. split; [exact N|]. rewrite <-M; exact Shape.
Qed.
Lemma released_memory_preserved before a T saved after : concrete_leave before a T saved after ->memory_preserved[release_marker a]before after.
Proof.
  intro Leave; inversion Leave; subst; intros b Own Away; pose proof(Forall_inv Away)as Ne.
  cbn in Ne; split; [split; assumption|]. cbn; unfold released_memory; destruct(Nat.eq_dec b a); congruence.
Qed.
Lemma released_storage_preserved before a T saved after : concrete_leave before a T saved after ->traced_storage[release_marker a]before after.
Proof.
  intro Leave; intros b U init Away[Own[N Shape]].
  assert(events_preserve[release_marker a]b)as Preserve by (constructor; [exact(Forall_inv Away)|constructor]).
  destruct(@released_memory_preserved before a T saved after Leave b Own Preserve)as[O M].
  split; [exact O|]. split; [exact N|]. rewrite <-M; exact Shape.
Qed.

Inductive structured_effect_run pred nl specs (impl:function_semantics)rho : world->structured_statement->world->list structured_event->Prop :=
  | SE_program w p after events : hybrid_effect_run pred nl specs impl rho w p after events ->
      structured_effect_run pred nl specs impl rho w(SProgram p)after(map Existing events)
  | SE_sequence w middle after a b ea eb : structured_effect_run pred nl specs impl rho w a middle ea ->
      structured_effect_run pred nl specs impl rho middle b after eb ->
      structured_effect_run pred nl specs impl rho w(SSequence a b)after(ea++eb)
  | SE_true w after g a b v events : cevaluates rho w g v ->v<>0 ->structured_effect_run pred nl specs impl rho w a after events ->
      structured_effect_run pred nl specs impl rho w(SConditional g a b)after events
  | SE_false w after g a b events : cevaluates rho w g 0 ->structured_effect_run pred nl specs impl rho w b after events ->
      structured_effect_run pred nl specs impl rho w(SConditional g a b)after events
  | SE_local w entered middle after loc x T body address events : concrete_declare w x T address entered ->
      structured_effect_run pred nl specs impl rho entered body middle events ->concrete_leave middle address T(wenv w)after ->
      structured_effect_run pred nl specs impl rho w(SLocal loc x T body)after(Allocated address T::events++[Released address])
  | SE_while_false w loc inv g body : cevaluates rho w g 0 ->structured_effect_run pred nl specs impl rho w(SWhile loc inv g body)w[]
  | SE_while_true w middle after loc inv g body v ea eb : cevaluates rho w g v ->v<>0 ->
      structured_effect_run pred nl specs impl rho w body middle ea ->structured_effect_run pred nl specs impl rho middle(SWhile loc inv g body)after eb ->
      structured_effect_run pred nl specs impl rho w(SWhile loc inv g body)after(ea++eb)
  | SE_rewrite w loc lhs rhs select upd :
      structured_effect_run pred nl specs impl rho w(SRewrite loc lhs rhs select upd)w[].
Lemma structured_effect_is_actual pred nl specs impl rho w p after events :
  structured_effect_run pred nl specs impl rho w p after events ->structured_runs impl rho w p after.
Proof.
  intro E; induction E.
  - apply SR_program; exact(@hybrid_effect_run_is_actual pred nl specs impl rho w p after events H).
  - eapply SR_sequence; eassumption.
  - eapply SR_true; eassumption.
  - eapply SR_false; eassumption.
  - eapply SR_local; eassumption.
  - apply SR_while_false; exact H.
  - eapply SR_while_true; eassumption.
  - constructor.
Qed.
Theorem structured_effects_preserve pred nl specs impl rho w p after events :
  structured_effect_run pred nl specs impl rho w p after events ->
  traced_frame(project_events events)w after /\traced_storage(project_events events)w after.
Proof.
  intro E; induction E.
  - rewrite project_existing; exact(hybrid_effects_preserve H).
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

Fixpoint structured_calls_ready pred nl specs impl rho w p : Prop := match p with
  | SProgram p=>hybrid_calls_ready pred nl specs impl rho w p
  | SSequence a b=>structured_calls_ready pred nl specs impl rho w a /\forall middle,
      structured_runs impl rho w a middle ->structured_calls_ready pred nl specs impl rho middle b
  | SConditional g a b=>forall v,cevaluates rho w g v ->
      (v<>0 ->structured_calls_ready pred nl specs impl rho w a) /\(v=0 ->structured_calls_ready pred nl specs impl rho w b)
  | SLocal _ x T body=>forall address entered,concrete_declare w x T address entered ->structured_calls_ready pred nl specs impl rho entered body
  | SWhile _ _ g body=>forall count reached,body_prefix(fun rho w after=>structured_runs impl rho w body after)rho g w count reached ->
      forall v,cevaluates rho reached g v ->v<>0 ->structured_calls_ready pred nl specs impl rho reached body
  | SRewrite _ _ _ _ _=>True end.
Theorem actual_structured_run_has_effects pred nl specs impl rho w p after :
  (forall fn,hybrid_declared_contract pred nl impl fn(hprivate(specs fn))(hrequires(specs fn))(hensures(specs fn))) ->
  structured_runs impl rho w p after ->structured_calls_ready pred nl specs impl rho w p ->
  exists events,structured_effect_run pred nl specs impl rho w p after events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - destruct(@actual_hybrid_run_has_effects pred nl specs impl rho w p after Contracts H Ready)as[events E].
    exists(map Existing events); constructor; exact E.
  - destruct Ready as[Ra Rb]; destruct(IHRun1 Ra)as[ea Ea]; destruct(IHRun2(Rb _ Run1))as[eb Eb].
    exists(ea++eb); econstructor; eassumption.
  - destruct(IHRun(proj1(Ready v H)H0))as[events E]; exists events; eapply SE_true; eassumption.
  - destruct(IHRun(proj2(Ready 0 H)eq_refl))as[events E]; exists events; eapply SE_false; eassumption.
  - destruct(IHRun(Ready address entered H))as[events E]; eexists; eapply SE_local; eassumption.
  - exists[]; constructor; exact H.
  - destruct(IHRun1(Ready 0 w(@BP_zero _ rho g w)v H H0))as[ea Ea].
    assert(structured_calls_ready pred nl specs impl rho middle(SWhile loc inv g body))as Tail.
    { intros count reached Prefix u Guard NZ; refine(Ready(S count)reached _ u Guard NZ).
      eapply body_prefix_prepend; eassumption. }
    destruct(IHRun2 Tail)as[eb Eb]; exists(ea++eb); eapply SE_while_true; eassumption.
  - exists[]; constructor.
Qed.

Inductive structured_effect_prefix pred nl specs impl rho guard body initial : nat->world->list structured_event->Prop :=
  | SEP_zero : structured_effect_prefix pred nl specs impl rho guard body initial 0 initial[]
  | SEP_step count before after value ea eb : structured_effect_prefix pred nl specs impl rho guard body initial count before ea ->
      cevaluates rho before guard value ->value<>0 ->structured_effect_run pred nl specs impl rho before body after eb ->
      structured_effect_prefix pred nl specs impl rho guard body initial(S count)after(ea++eb).
Lemma structured_prefix_is_actual pred nl specs impl rho guard body initial count after events :
  structured_effect_prefix pred nl specs impl rho guard body initial count after events ->
  body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count after.
Proof. intro Prefix; induction Prefix; [constructor|]. eapply BP_step; [exact IHPrefix|exact H|exact H0|eapply structured_effect_is_actual; exact H1]. Qed.
Theorem structured_prefix_preserves pred nl specs impl rho guard body initial count after events :
  structured_effect_prefix pred nl specs impl rho guard body initial count after events ->
  traced_frame(project_events events)initial after /\traced_storage(project_events events)initial after.
Proof.
  intro Prefix; induction Prefix.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - rewrite project_events_app; destruct IHPrefix as[Fa Sa]; destruct(structured_effects_preserve H1)as[Fb Sb]; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eassumption.
Qed.
Theorem actual_structured_prefix_has_effects pred nl specs impl rho guard body initial count after loc inv :
  (forall fn,hybrid_declared_contract pred nl impl fn(hprivate(specs fn))(hrequires(specs fn))(hensures(specs fn))) ->
  structured_calls_ready pred nl specs impl rho initial(SWhile loc inv guard body) ->
  body_prefix(fun rho w after=>structured_runs impl rho w body after)rho guard initial count after ->
  exists events,structured_effect_prefix pred nl specs impl rho guard body initial count after events.
Proof.
  intros Contracts Ready Prefix; induction Prefix; [exists[]; constructor|].
  destruct IHPrefix as[ea Ea].
  destruct(@actual_structured_run_has_effects pred nl specs impl rho before body after Contracts H1(Ready count before Prefix value H H0))as[eb Eb].
  exists(ea++eb); eapply SEP_step; eassumption.
Qed.

Lemma structured_calls_ready_agree p : forall pred nl specs impl rho rho' w,
  agree_on(structured_vars specs p)rho rho' ->structured_calls_ready pred nl specs impl rho w p ->
  structured_calls_ready pred nl specs impl rho' w p.
Proof.
  induction p as[p|a IHa b IHb|g a IHa b IHb|loc x T body IH|loc inv g body IH|loc lhs rhs select upd];
    intros pred nl specs impl rho rho' w Agree Ready; cbn in Agree,Ready|-*.
  - eapply hybrid_calls_ready_agree; eassumption.
  - destruct Ready as[A B]; split.
    + eapply IHa; [intros z H; apply Agree,in_or_app; auto|exact A].
    + intros middle Run; eapply IHb; [intros z H; apply Agree,in_or_app; auto|apply B].
      eapply(@structured_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Agree,in_or_app; auto].
  - intros v Eval; assert(cevaluates rho w g v)as E.
    { eapply cevaluates_agree; [|exact Eval]. intros z H; symmetry; apply Agree; repeat rewrite in_app_iff; auto. }
    destruct(Ready v E)as[A B]; split; intro Enabled; [eapply IHa|eapply IHb];
      try(intros z H; apply Agree; repeat rewrite in_app_iff; auto); auto.
  - intros address entered Decl; eapply IH; [exact Agree|apply Ready with(address:=address); exact Decl].
  - intros count reached Prefix v Eval NZ.
    assert(agree_on(cexpr_vars g)rho rho')as Ag by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    assert(agree_on(structured_vars specs body)rho rho')as Ab by(intros z H; apply Agree; repeat rewrite in_app_iff; auto).
    apply(IH pred nl specs impl rho rho' reached Ab).
    refine(Ready count reached _ v _ NZ).
    + eapply body_prefix_agree; [|intros z H; symmetry; apply Ag,H|exact Prefix].
      intros before after Run; eapply(@structured_runs_agree specs impl rho' rho); [exact Run|intros z H; symmetry; apply Ab,H].
    + eapply cevaluates_agree; [intros z H; symmetry; apply Ag,H|exact Eval].
  - exact I.
Qed.
