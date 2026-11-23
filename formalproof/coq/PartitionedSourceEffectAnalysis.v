From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS CallArguments TemplateCall SourceCall ProgramExec
  HybridEffects EffectAnalysis MixedAssertions MixedContractKinds MixedProgram MixedEffects.
From HybridQCP Require Import ReadSourceAssertions PartitionedSourceProgram PartitionedSourceEffects MixedEffects.
Import ListNotations.
Set Implicit Arguments.

(* Source calls export protected effects. The marker is always true; it does
   not describe an NL branch in the source assertion. *)
Definition source_effect_pre pred nl rho values before pre kind consumed :=
 kind=true /\read_source_meaning pred nl rho values before pre consumed.
Definition partitioned_describes_event pred nl specs rho env hints event := match event with
  | Wrote a=>may_write hints env a
  | Called hybrid consumed protected=>exists fn es values before,
      In(CallSite fn es)hints /\ wenv before=env /\ arguments_evaluate rho before es values /\
      subperm consumed(wperm before) /\ source_effect_pre pred nl rho values before(ps_requires(specs fn))hybrid consumed /\
      Called hybrid consumed protected=Called hybrid consumed(ps_private(specs fn)values before) end.
Lemma partitioned_describes_monotone pred nl specs rho env small large event :
  (forall hint,In hint small ->In hint large) -> partitioned_describes_event pred nl specs rho env small event ->
  partitioned_describes_event pred nl specs rho env large event.
Proof.
  intros Included D; destruct event as[a|b pc private]; cbn in D|-*.
  - destruct D as[Any|[x[X E]]]; [left; apply Included,Any|right; exists x; auto].
  - destruct D as[fn[es[values[before[Site Rest]]]]]; exists fn,es,values,before; auto.
Qed.
Lemma partitioned_described_append_left pred nl specs rho env xs ys events :
  Forall(partitioned_describes_event pred nl specs rho env xs)events ->
  Forall(partitioned_describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@partitioned_describes_monotone pred nl specs rho env xs(xs++ys)event
    ltac:(intros hint H; apply in_or_app; left; exact H)D).
Qed.
Lemma partitioned_described_append_right pred nl specs rho env xs ys events :
  Forall(partitioned_describes_event pred nl specs rho env ys)events ->
  Forall(partitioned_describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@partitioned_describes_monotone pred nl specs rho env ys(xs++ys)event
    ltac:(intros hint H; apply in_or_app; right; exact H)D).
Qed.

Theorem partitioned_effects_match_syntax pred nl specs impl rho before p after events :
  partitioned_effect_run pred nl specs impl rho before p after events ->
  Forall(partitioned_describes_event pred nl specs rho(wenv before)(effect_hints p))events.
Proof.
  intro Run; induction Run.
  - constructor.
  - constructor; [|constructor]. destruct l; cbn.
    + right; exists x; split; [left; reflexivity|inversion H; subst; assumption].
    + left; left; reflexivity.
    + left; left; reflexivity.
    + left; left; reflexivity.
  - constructor.
    + exists fn,es,values,w; split; [left; reflexivity|]. split; [reflexivity|].
      split; [exact H|]. split; [exact H1|]. split; [split; [reflexivity|exact H2]|reflexivity].
    + constructor; [|constructor]. right; exists x; split; [right; left; reflexivity|exact H0].
  - apply Forall_app; split; [apply partitioned_described_append_left,IHRun1|].
    pose proof(traced_environment(proj1(partitioned_effects_preserve Run1)))as Env.
    apply partitioned_described_append_right; rewrite <-Env; exact IHRun2.
  - apply partitioned_described_append_left,IHRun.
  - apply partitioned_described_append_right,IHRun.
Qed.
Definition partitioned_owned_calls_protect pred nl specs rho env hints a := forall fn es values before consumed kind,
  In(CallSite fn es)hints -> wenv before=env -> arguments_evaluate rho before es values ->
  subperm consumed(wperm before) -> source_effect_pre pred nl rho values before(ps_requires(specs fn))kind consumed ->
  wperm before a -> event_preserves(Called kind consumed(ps_private(specs fn)values before))a.
Lemma partitioned_owned_calls_restrict pred nl specs rho env small large a :
  (forall hint,In hint small ->In hint large) -> partitioned_owned_calls_protect pred nl specs rho env large a ->
  partitioned_owned_calls_protect pred nl specs rho env small a.
Proof. intros Incl Protect fn es values before consumed kind Site Env Args Sub Pre Own; eapply Protect; eauto. Qed.
Theorem partitioned_owned_effects_preserve pred nl specs impl rho before p after events a :
  partitioned_effect_run pred nl specs impl rho before p after events ->
  partitioned_owned_calls_protect pred nl specs rho(wenv before)(effect_hints p)a -> wperm before a ->
  events_preserve_storage events a /\ wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own.
  - split; [constructor|exact Own].
  - split; [constructor; [exact I|constructor]|]. inversion H1; subst; exact Own.
  - assert(event_preserves(Called true pc(ps_private(specs fn)values w))a)as Protected.
    { eapply Protect; [left; reflexivity|reflexivity|exact H|exact H1|split; [reflexivity|exact H2]|exact Own]. }
    assert(wperm middle a)as Middle.
    { exact(proj1(@traced_memory _ _ _ (@traced_mixed_call_frame true w pc(ps_private(specs fn)values w)middle H4)
        a Own ltac:(constructor; [exact Protected|constructor]))). }
    split.
    + constructor; [exact Protected|constructor; [exact I|constructor]].
    + inversion H5; subst; exact Middle.
  - assert(partitioned_owned_calls_protect pred nl specs rho(wenv w)(effect_hints a0)a)as ProtectA.
    { eapply partitioned_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin. }
    destruct(IHRun1 ProtectA Own)as[First OwnedMiddle].
    pose proof(traced_environment(proj1(partitioned_effects_preserve Run1)))as Env.
    assert(partitioned_owned_calls_protect pred nl specs rho(wenv w1)(effect_hints b)a)as ProtectB.
    { rewrite Env; eapply partitioned_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin. }
    destruct(IHRun2 ProtectB OwnedMiddle)as[Rest OwnedAfter]; split; [apply Forall_app; auto|exact OwnedAfter].
  - apply IHRun; [|exact Own]. eapply partitioned_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin.
  - apply IHRun; [|exact Own]. eapply partitioned_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin.
Qed.
Lemma partitioned_storage_write_preserve pred nl specs rho env hints events a :
  Forall(partitioned_describes_event pred nl specs rho env hints)events -> events_preserve_storage events a ->
  ~may_write hints env a -> events_preserve events a.
Proof.
  intros Summary; induction Summary as[|event events D Rest IH]; intros Storage Away; [constructor|].
  constructor; [|apply IH; [exact(Forall_inv_tail Storage)|exact Away]].
  destruct event as[b|hybrid pc private].
  - cbn; intro Eq; subst b; contradiction.
  - exact(Forall_inv Storage).
Qed.


Lemma partitioned_call_free_protects pred nl specs rho env hints a :
  (forall fn es,~In(CallSite fn es)hints) ->partitioned_owned_calls_protect pred nl specs rho env hints a.
Proof. intros Absent fn es values before consumed kind Site; exfalso; exact(Absent fn es Site). Qed.
