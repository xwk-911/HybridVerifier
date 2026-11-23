From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS CallArguments TemplateCall SourceCall ProgramExec
  HybridEffects EffectAnalysis MixedAssertions MixedContractKinds MixedProgram MixedEffects.
From HybridQCP Require Import ReadSourceAssertions PartitionedSourceProgram PartitionedSourceEffects MixedEffects NLFootprintSupport.
From HybridQCP Require Import SupportedObservedEffects.
Import ListNotations.
Set Implicit Arguments.

(* The marker false records the complement frame exported by the supported
   contract, including when the actual source assertion contains NL. *)
Definition supported_effect_pre pred nl demand rho values before formula kind consumed :=
 kind=false /\read_source_meaning pred(supported_nl nl demand(wperm before))rho values before formula consumed.
Definition supported_describes_event pred nl demand pre rho env hints event := match event with
  | Wrote a=>may_write hints env a
  | Called hybrid consumed protected=>exists fn es values before,
      In(CallSite fn es)hints /\ wenv before=env /\ arguments_evaluate rho before es values /\
      subperm consumed(wperm before) /\ supported_effect_pre pred nl demand rho values before(pre fn)hybrid consumed /\
      Called hybrid consumed protected=Called hybrid consumed(fun _=>False) end.
Lemma supported_describes_monotone pred nl demand pre rho env small large event :
  (forall hint,In hint small ->In hint large) -> supported_describes_event pred nl demand pre rho env small event ->
  supported_describes_event pred nl demand pre rho env large event.
Proof.
  intros Included D; destruct event as[a|b logical private]; cbn in D|-*.
  - destruct D as[Any|[x[X E]]]; [left; apply Included,Any|right; exists x; auto].
  - destruct D as[fn[es[values[before[Site Rest]]]]]; exists fn,es,values,before; auto.
Qed.
Lemma supported_described_append_left pred nl demand pre rho env xs ys events :
  Forall(supported_describes_event pred nl demand pre rho env xs)events ->
  Forall(supported_describes_event pred nl demand pre rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@supported_describes_monotone pred nl demand pre rho env xs(xs++ys)event
    ltac:(intros hint H; apply in_or_app; left; exact H)D).
Qed.
Lemma supported_described_append_right pred nl demand pre rho env xs ys events :
  Forall(supported_describes_event pred nl demand pre rho env ys)events ->
  Forall(supported_describes_event pred nl demand pre rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@supported_describes_monotone pred nl demand pre rho env ys(xs++ys)event
    ltac:(intros hint H; apply in_or_app; right; exact H)D).
Qed.

Theorem supported_effects_match_syntax pred nl demand pre impl rho before p after events :
  supported_effect_run pred nl demand pre impl rho before p after events ->
  Forall(supported_describes_event pred nl demand pre rho(wenv before)(effect_hints p))events.
Proof.
  intro Run; induction Run.
  - constructor.
  - constructor; [|constructor]. destruct lhs as[x|ptr|base field|base index op]; cbn.
    + right; exists x; split; [left; reflexivity|inversion H; subst; assumption].
    + left; left; reflexivity.
    + left; left; reflexivity.
    + left; left; reflexivity.
  - constructor.
    + exists fn,es,values,w; split; [left; reflexivity|]. split; [reflexivity|].
      split; [exact H|]. split; [exact H1|]. split; [split; [reflexivity|exact H2]|reflexivity].
    + constructor; [|constructor]. right; exists x; split; [right; left; reflexivity|exact H0].
  - apply Forall_app; split; [apply supported_described_append_left,IHRun1|].
    pose proof(traced_environment(proj1(supported_effects_preserve Run1)))as Env.
    apply supported_described_append_right; rewrite <-Env; exact IHRun2.
  - apply supported_described_append_left,IHRun.
  - apply supported_described_append_right,IHRun.
Qed.
Definition supported_owned_calls_protect pred nl demand pre rho env hints a := forall fn es values before consumed kind,
  In(CallSite fn es)hints -> wenv before=env -> arguments_evaluate rho before es values ->
  subperm consumed(wperm before) -> supported_effect_pre pred nl demand rho values before(pre fn)kind consumed ->
  wperm before a -> event_preserves(Called kind consumed(fun _=>False))a.
Lemma supported_owned_calls_restrict pred nl demand pre rho env small large a :
  (forall hint,In hint small ->In hint large) -> supported_owned_calls_protect pred nl demand pre rho env large a ->
  supported_owned_calls_protect pred nl demand pre rho env small a.
Proof. intros Incl Protect fn es values before consumed kind Site Env Args Sub Pre Own; eapply Protect; eauto. Qed.
Theorem supported_owned_effects_preserve pred nl demand pre impl rho before p after events a :
  supported_effect_run pred nl demand pre impl rho before p after events ->
  supported_owned_calls_protect pred nl demand pre rho(wenv before)(effect_hints p)a -> wperm before a ->
  events_preserve_storage events a /\ wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own.
  - split; [constructor|exact Own].
  - split; [constructor; [exact I|constructor]|]. inversion H1; subst; exact Own.
  - assert(event_preserves(Called false logical(fun _=>False))a)as Protected.
    { eapply Protect; [left; reflexivity|reflexivity|exact H|exact H1|split; [reflexivity|exact H2]|exact Own]. }
    assert(wperm middle a)as Middle.
    { exact(proj1(@traced_memory _ _ _ (proj1(supported_call_trace H4))
        a Own ltac:(constructor; [exact Protected|constructor]))). }
    split.
    + constructor; [exact Protected|constructor; [exact I|constructor]].
    + inversion H5; subst; exact Middle.
  - assert(supported_owned_calls_protect pred nl demand pre rho(wenv w)(effect_hints a0)a)as ProtectA.
    { eapply supported_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin. }
    destruct(IHRun1 ProtectA Own)as[First OwnedMiddle].
    pose proof(traced_environment(proj1(supported_effects_preserve Run1)))as Env.
    assert(supported_owned_calls_protect pred nl demand pre rho(wenv middle)(effect_hints b)a)as ProtectB.
    { rewrite Env; eapply supported_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin. }
    destruct(IHRun2 ProtectB OwnedMiddle)as[Rest OwnedAfter]; split; [apply Forall_app; auto|exact OwnedAfter].
  - apply IHRun; [|exact Own]. eapply supported_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin.
  - apply IHRun; [|exact Own]. eapply supported_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin.
Qed.
Lemma supported_storage_write_preserve pred nl demand pre rho env hints events a :
  Forall(supported_describes_event pred nl demand pre rho env hints)events -> events_preserve_storage events a ->
  ~may_write hints env a -> events_preserve events a.
Proof.
  intros Summary; induction Summary as[|event events D Rest IH]; intros Storage Away; [constructor|].
  constructor; [|apply IH; [exact(Forall_inv_tail Storage)|exact Away]].
  destruct event as[b|hybrid logical private].
  - cbn; intro Eq; subst b; contradiction.
  - exact(Forall_inv Storage).
Qed.


Lemma supported_call_free_protects pred nl demand pre rho env hints a :
  (forall fn es,~In(CallSite fn es)hints) ->supported_owned_calls_protect pred nl demand pre rho env hints a.
Proof. intros Absent fn es values before consumed kind Site; exfalso; exact(Absent fn es Site). Qed.
