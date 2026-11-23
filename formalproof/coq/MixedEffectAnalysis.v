From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS CallArguments TemplateCall SourceCall ProgramExec
  HybridEffects EffectAnalysis MixedAssertions MixedContractKinds MixedProgram MixedEffects.
Import ListNotations.
Set Implicit Arguments.

(* Reuse the same syntax-derived write hints and conservative havoc selector.
   Call protection quantifies over the actual full-contract branch kind. *)
Definition mixed_describes_event pred nl specs rho env hints event := match event with
  | Wrote a=>may_write hints env a
  | Called hybrid consumed protected=>exists fn es values before,
      In(CallSite fn es)hints /\ wenv before=env /\ arguments_evaluate rho before es values /\
      subperm consumed(wperm before) /\ mixed_kind_meaning pred nl rho values before(mrequires(specs fn))hybrid consumed /\
      Called hybrid consumed protected=Called hybrid consumed(mprivate(specs fn)values before) end.
Lemma mixed_describes_monotone pred nl specs rho env small large event :
  (forall hint,In hint small ->In hint large) -> mixed_describes_event pred nl specs rho env small event ->
  mixed_describes_event pred nl specs rho env large event.
Proof.
  intros Included D; destruct event as[a|b pc private]; cbn in D|-*.
  - destruct D as[Any|[x[X E]]]; [left; apply Included,Any|right; exists x; auto].
  - destruct D as[fn[es[values[before[Site Rest]]]]]; exists fn,es,values,before; auto.
Qed.
Lemma mixed_described_append_left pred nl specs rho env xs ys events :
  Forall(mixed_describes_event pred nl specs rho env xs)events ->
  Forall(mixed_describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@mixed_describes_monotone pred nl specs rho env xs(xs++ys)event
    ltac:(intros hint H; apply in_or_app; left; exact H)D).
Qed.
Lemma mixed_described_append_right pred nl specs rho env xs ys events :
  Forall(mixed_describes_event pred nl specs rho env ys)events ->
  Forall(mixed_describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@mixed_describes_monotone pred nl specs rho env ys(xs++ys)event
    ltac:(intros hint H; apply in_or_app; right; exact H)D).
Qed.

Theorem mixed_effects_match_syntax pred nl specs impl rho before p after events :
  mixed_effect_run pred nl specs impl rho before p after events ->
  Forall(mixed_describes_event pred nl specs rho(wenv before)(effect_hints p))events.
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
      split; [exact H|]. split; [exact H1|]. split; [exact H2|reflexivity].
    + constructor; [|constructor]. right; exists x; split; [right; left; reflexivity|exact H0].
  - apply Forall_app; split; [apply mixed_described_append_left,IHRun1|].
    pose proof(traced_environment(proj1(mixed_effects_preserve Run1)))as Env.
    apply mixed_described_append_right; rewrite <-Env; exact IHRun2.
  - apply mixed_described_append_left,IHRun.
  - apply mixed_described_append_right,IHRun.
Qed.
Definition mixed_owned_calls_protect pred nl specs rho env hints a := forall fn es values before consumed kind,
  In(CallSite fn es)hints -> wenv before=env -> arguments_evaluate rho before es values ->
  subperm consumed(wperm before) -> mixed_kind_meaning pred nl rho values before(mrequires(specs fn))kind consumed ->
  wperm before a -> event_preserves(Called kind consumed(mprivate(specs fn)values before))a.
Lemma mixed_owned_calls_restrict pred nl specs rho env small large a :
  (forall hint,In hint small ->In hint large) -> mixed_owned_calls_protect pred nl specs rho env large a ->
  mixed_owned_calls_protect pred nl specs rho env small a.
Proof. intros Incl Protect fn es values before consumed kind Site Env Args Sub Pre Own; eapply Protect; eauto. Qed.
Theorem mixed_owned_effects_preserve pred nl specs impl rho before p after events a :
  mixed_effect_run pred nl specs impl rho before p after events ->
  mixed_owned_calls_protect pred nl specs rho(wenv before)(effect_hints p)a -> wperm before a ->
  events_preserve_storage events a /\ wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own.
  - split; [constructor|exact Own].
  - split; [constructor; [exact I|constructor]|]. inversion H1; subst; exact Own.
  - assert(event_preserves(Called kind pc(mprivate(specs fn)values w))a)as Protected.
    { eapply Protect; [left; reflexivity|reflexivity|exact H|exact H1|exact H2|exact Own]. }
    assert(wperm middle a)as Middle.
    { exact(proj1(@traced_memory _ _ _ (@traced_mixed_call_frame kind w pc(mprivate(specs fn)values w)middle H4)
        a Own ltac:(constructor; [exact Protected|constructor]))). }
    split.
    + constructor; [exact Protected|constructor; [exact I|constructor]].
    + inversion H5; subst; exact Middle.
  - assert(mixed_owned_calls_protect pred nl specs rho(wenv w)(effect_hints a0)a)as ProtectA.
    { eapply mixed_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin. }
    destruct(IHRun1 ProtectA Own)as[First OwnedMiddle].
    pose proof(traced_environment(proj1(mixed_effects_preserve Run1)))as Env.
    assert(mixed_owned_calls_protect pred nl specs rho(wenv w1)(effect_hints b)a)as ProtectB.
    { rewrite Env; eapply mixed_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin. }
    destruct(IHRun2 ProtectB OwnedMiddle)as[Rest OwnedAfter]; split; [apply Forall_app; auto|exact OwnedAfter].
  - apply IHRun; [|exact Own]. eapply mixed_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin.
  - apply IHRun; [|exact Own]. eapply mixed_owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin.
Qed.
Lemma mixed_storage_write_preserve pred nl specs rho env hints events a :
  Forall(mixed_describes_event pred nl specs rho env hints)events -> events_preserve_storage events a ->
  ~may_write hints env a -> events_preserve events a.
Proof.
  intros Summary; induction Summary as[|event events D Rest IH]; intros Storage Away; [constructor|].
  constructor; [|apply IH; [exact(Forall_inv_tail Storage)|exact Away]].
  destruct event as[b|hybrid pc private].
  - cbn; intro Eq; subst b; contradiction.
  - exact(Forall_inv Storage).
Qed.


Lemma mixed_call_free_protects pred nl specs rho env hints a :
  (forall fn es,~In(CallSite fn es)hints) ->mixed_owned_calls_protect pred nl specs rho env hints a.
Proof. intros Absent fn es values before consumed kind Site; exfalso; exact(Absent fn es Site). Qed.
