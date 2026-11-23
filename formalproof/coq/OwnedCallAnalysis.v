From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS CallArguments SourceCall ProgramExec
  HybridContracts HybridInstantiation HybridCallBoundary HybridProgram HybridEffects HybridHavoc
  LoopPrefixes HybridLoopEffects Havoc SourceLoop FramedLoopPrefixes EffectAnalysis.
Import ListNotations.
Set Implicit Arguments.

(* Unlike unconditional calls_protect, this asks a call to protect only an
   address actually owned on entry to that call. Ownership is propagated
   through the real execution below, rather than postulated at all sites. *)
Definition owned_calls_protect pred nl specs rho env hints a := forall fn es values before consumed,
  In(CallSite fn es)hints -> wenv before=env -> arguments_evaluate rho before es values ->
  subperm consumed(wperm before) -> hybrid_template_meaning pred nl rho values before(hrequires(specs fn))consumed ->
  wperm before a -> event_preserves(call_event(hrequires(specs fn))consumed(hprivate(specs fn)values before))a.
Lemma unconditional_implies_owned pred nl specs rho env hints a :
  calls_protect pred nl specs rho env hints a -> owned_calls_protect pred nl specs rho env hints a.
Proof. intros Protect fn es values before consumed Site Env Args Sub Pre Own; eapply Protect; eauto. Qed.
Lemma owned_calls_restrict pred nl specs rho env small large a :
  (forall hint,In hint small ->In hint large) -> owned_calls_protect pred nl specs rho env large a ->
  owned_calls_protect pred nl specs rho env small a.
Proof. intros Incl Protect fn es values before consumed Site Env Args Sub Pre Own; eapply Protect; eauto. Qed.
Lemma call_storage_protection pre consumed private a :
  event_preserves(call_event pre consumed private)a -> event_preserves_storage(call_event pre consumed private)a.
Proof. unfold call_event; destruct(template_nl pre); exact(fun H=>H). Qed.

Theorem owned_call_effects_preserve pred nl specs impl rho before p after events a :
  hybrid_effect_run pred nl specs impl rho before p after events ->
  owned_calls_protect pred nl specs rho(wenv before)(effect_hints p)a -> wperm before a ->
  events_preserve_storage events a /\ wperm after a.
Proof.
  intro Run; induction Run; intros Protect Own.
  - split; [constructor|exact Own].
  - split; [constructor; [exact I|constructor]|]. inversion H1; subst; exact Own.
  - assert(event_preserves(call_event(hrequires(specs fn))pc(hprivate(specs fn)values w))a)as Protected.
    { eapply Protect; [left; reflexivity|reflexivity|exact H|exact H1|exact H2|exact Own]. }
    assert(wperm middle a)as Middle.
    { exact(proj1(@traced_memory _ _ _ (@traced_call_frame(hrequires(specs fn))w pc(hprivate(specs fn)values w)middle H4)
        a Own ltac:(constructor; [exact Protected|constructor]))). }
    split.
    + constructor; [apply call_storage_protection,Protected|constructor; [exact I|constructor]].
    + inversion H5; subst; exact Middle.
  - assert(owned_calls_protect pred nl specs rho(wenv w)(effect_hints a0)a)as ProtectA.
    { eapply owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin. }
    destruct(IHRun1 ProtectA Own)as[First OwnedMiddle].
    pose proof(traced_environment(proj1(hybrid_effects_preserve Run1)))as Env.
    assert(owned_calls_protect pred nl specs rho(wenv w1)(effect_hints b)a)as ProtectB.
    { rewrite Env; eapply owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin. }
    destruct(IHRun2 ProtectB OwnedMiddle)as[Rest OwnedAfter]; split; [apply Forall_app; auto|exact OwnedAfter].
  - apply IHRun; [|exact Own]. eapply owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; left; exact Hin.
  - apply IHRun; [|exact Own]. eapply owned_calls_restrict; [|exact Protect]. intros hint Hin; apply in_or_app; right; exact Hin.
Qed.
Theorem owned_call_prefix_preserves pred nl specs impl rho guard body count initial after events a :
  hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  owned_calls_protect pred nl specs rho(wenv initial)(effect_hints body)a -> wperm initial a ->
  events_preserve_storage events a /\ wperm after a.
Proof.
  intro Prefix; induction Prefix; intros Protect Own; [split; [constructor|exact Own]|].
  destruct(@owned_call_effects_preserve pred nl specs impl rho w body w1 first a H1 Protect Own)as[First OwnedMiddle].
  pose proof(traced_environment(proj1(hybrid_effects_preserve H1)))as Env.
  assert(owned_calls_protect pred nl specs rho(wenv w1)(effect_hints body)a)as Protect1 by(rewrite Env; exact Protect).
  destruct(IHPrefix Protect1 OwnedMiddle)as[Rest OwnedAfter]; split; [apply Forall_app; auto|exact OwnedAfter].
Qed.
Lemma storage_and_write_bounds_preserve pred nl specs rho env hints events a :
  Forall(describes_event pred nl specs rho env hints)events -> events_preserve_storage events a ->
  ~may_write hints env a -> events_preserve events a.
Proof.
  intros Summary; induction Summary as[|event events D Rest IH]; intros Storage Away; [constructor|].
  constructor; [|apply IH; [exact(Forall_inv_tail Storage)|exact Away]].
  destruct event as[b|hybrid pc private].
  - cbn; intro Eq; subst b; contradiction.
  - exact(Forall_inv Storage).
Qed.

Theorem owned_analyzed_storage_scope pred nl specs impl rho check s initial guard body count after events hs :
  symcheck_sound check -> models pred nl rho s initial ->
  hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  (forall r,In r hs ->In r(h(freeze s))) ->
  (forall r,In r hs ->exists c,r=Storage c /\
    owned_calls_protect pred nl specs rho(wenv initial)(effect_hints body)(denote rho(address c))) ->
  traced_heap_scope(select_havoc check s(effect_hints body))pred rho initial events hs.
Proof.
  intros Sound Model Prefix Included Cells r Member; destruct(Cells r Member)as[c[-> Protect]].
  pose proof(@snapshot_resource_holds pred nl rho(freeze s)initial(Storage c)Model(or_introl(Included _ Member)))as Resource.
  pose proof(@storage_holds_cell pred rho initial c Resource)as[Own Rest].
  destruct(@owned_call_prefix_preserves pred nl specs impl rho guard body count initial after events
    (denote rho(address c))Prefix Protect Own)as[Protected StillOwned].
  pose proof(prefix_effects_match_syntax Prefix)as Summary.
  unfold traced_resource_scope; destruct(select_havoc check s(effect_hints body)(Storage c))eqn:Selected; [exact Protected|].
  intros p Meaning a CellOwn.
  assert(a=denote rho(address c))as Eq.
  { destruct c as[a0 T[v|]]; cbn in Meaning|-*; destruct Meaning as[_[_ Foot]]; apply Foot,CellOwn. }
  subst a; eapply storage_and_write_bounds_preserve; [exact Summary|exact Protected|].
  eapply unselected_storage_not_written; eauto.
Qed.

Theorem source_loop_prefix_with_owned_analysis pred nl impl rho cert check wu cu specs code loc kb kc select s initial
    invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) ->
  (forall r,In r(filter kb(h(freeze s))) ->exists c,r=Storage c /\
    owned_calls_protect pred nl specs rho(wenv initial)(effect_hints body)(denote rho(address c))) ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc(select_havoc check s(effect_hints body))select
    s invariant guard body n log Q=(true,final) -> log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after,while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Select Model Wf Bound Bi Bg Bb Keep Cells Run Valid.
  eapply source_loop_prefix_sound; try eassumption.
  intros count reached events Effects.
  eapply owned_analyzed_storage_scope; [exact(program_solver Interfaces)|exact Model|exact Effects| |exact Cells].
  intros r Member; apply filter_In in Member; exact(proj1 Member).
Qed.
