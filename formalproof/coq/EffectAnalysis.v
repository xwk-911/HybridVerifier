From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders AssignmentCPS CallArguments SourceCall ProgramExec HybridContracts HybridInstantiation HybridProgram HybridEffects HybridHavoc
  LoopPrefixes HybridLoopEffects Havoc SourceLoop FramedLoopPrefixes.
Import ListNotations.
Set Implicit Arguments.

Inductive effect_hint := LocalWrite (x:nat) | UnknownWrite | CallSite (fn:nat)(args:list cexpr).
Fixpoint effect_hints p := match p with
  | PSkip=>[]
  | PAssign _ (LocalLvalue x) _ _=>[LocalWrite x]
  | PAssign _ _ _ _=>[UnknownWrite]
  | PCall _ fn es x _=>[CallSite fn es;LocalWrite x]
  | PSeq a b | PIf _ a b=>effect_hints a++effect_hints b end.
Definition may_write hints (env:cenv) a := In UnknownWrite hints \/ exists x,In(LocalWrite x)hints /\ env x=Some a.
Definition describes_event pred nl specs rho env hints event := match event with
  | Wrote a=>may_write hints env a
  | Called hybrid consumed protected=>exists fn es values before,
      In(CallSite fn es)hints /\ wenv before=env /\ arguments_evaluate rho before es values /\
      subperm consumed(wperm before) /\ hybrid_template_meaning pred nl rho values before(hrequires(specs fn))consumed /\
      Called hybrid consumed protected=call_event(hrequires(specs fn))consumed(hprivate(specs fn)values before) end.
Lemma describes_monotone pred nl specs rho env small large event :
  (forall hint,In hint small ->In hint large) -> describes_event pred nl specs rho env small event ->
  describes_event pred nl specs rho env large event.
Proof.
  intros Included D; destruct event as[a|b pc private]; cbn in D|-*.
  - destruct D as[Any|[x[X E]]]; [left; apply Included,Any|right; exists x; auto].
  - destruct D as[fn[es[values[before[Site Rest]]]]]; exists fn,es,values,before; auto.
Qed.
Lemma described_append_left pred nl specs rho env xs ys events :
  Forall(describes_event pred nl specs rho env xs)events ->
  Forall(describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@describes_monotone pred nl specs rho env xs(xs++ys)event
    ltac:(intros hint H; apply in_or_app; left; exact H)D).
Qed.
Lemma described_append_right pred nl specs rho env xs ys events :
  Forall(describes_event pred nl specs rho env ys)events ->
  Forall(describes_event pred nl specs rho env(xs++ys))events.
Proof.
  intro Events; eapply Forall_impl; [|exact Events]. intros event D.
  exact(@describes_monotone pred nl specs rho env ys(xs++ys)event
    ltac:(intros hint H; apply in_or_app; right; exact H)D).
Qed.

Theorem actual_effects_match_syntax pred nl specs impl rho before p after events :
  hybrid_effect_run pred nl specs impl rho before p after events ->
  Forall(describes_event pred nl specs rho(wenv before)(effect_hints p))events.
Proof.
  intro Run; induction Run.
  - constructor.
  - constructor; [|constructor]. destruct l; cbn.
    + right; exists x; split; [left; reflexivity|inversion H; subst; assumption].
    + left; left; reflexivity.
    + left; left; reflexivity.
    + left; left; reflexivity.
  - constructor.
    + unfold describes_event,call_event; destruct(template_nl(hrequires(specs fn)))eqn:Mode.
      all: exists fn,es,values,w; split; [left; reflexivity|]; split; [reflexivity|];
        split; [exact H|]; split; [exact H1|]; split; [exact H2|]; unfold call_event; rewrite Mode; reflexivity.
    + constructor; [|constructor]. right; exists x; split; [right; left; reflexivity|exact H0].
  - apply Forall_app; split; [apply described_append_left,IHRun1|].
    pose proof(traced_environment(proj1(hybrid_effects_preserve Run1)))as Env.
    apply described_append_right; rewrite <-Env; exact IHRun2.
  - apply described_append_left,IHRun.
  - apply described_append_right,IHRun.
Qed.
Theorem prefix_effects_match_syntax pred nl specs impl rho guard body count initial after events :
  hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  Forall(describes_event pred nl specs rho(wenv initial)(effect_hints body))events.
Proof.
  intro Prefix; induction Prefix; [constructor|]. apply Forall_app; split.
  - eapply actual_effects_match_syntax; exact H1.
  - pose proof(traced_environment(proj1(hybrid_effects_preserve H1)))as Env; rewrite <-Env; exact IHPrefix.
Qed.

(* A specification-level obligation at each syntactic call site, including
   its actual argument expressions. It does not assume a whole execution's
   frame/safety. Precise calls protect addresses outside their consumed
   footprint; hybrid calls protect the contract's explicit private region. *)
Definition calls_protect pred nl specs rho env hints a := forall fn es values before consumed,
  In(CallSite fn es)hints -> wenv before=env -> arguments_evaluate rho before es values ->
  subperm consumed(wperm before) -> hybrid_template_meaning pred nl rho values before(hrequires(specs fn))consumed ->
  event_preserves(call_event(hrequires(specs fn))consumed(hprivate(specs fn)values before))a.
Theorem summarized_preservation pred nl specs rho env hints events a :
  Forall(describes_event pred nl specs rho env hints)events -> calls_protect pred nl specs rho env hints a ->
  events_preserve_storage events a /\ (~may_write hints env a -> events_preserve events a).
Proof.
  intros Events Calls; induction Events as[|event events D Rest IH]; [split; constructor|].
  destruct IH as[Storage Values]; split.
  - constructor; [|exact Storage]. destruct event as[b|b pc private]; [exact I|].
    destruct D as[fn[es[values[before[Site[Env[Args[Sub[Pre Eq]]]]]]]]]; rewrite Eq; eapply Calls; eauto.
  - intro Away; constructor; [|apply Values,Away]. destruct event as[b|b pc private].
    + cbn; intro Eq; subst b; contradiction.
    + destruct D as[fn[es[values[before[Site[Env[Args[Sub[Pre Eq]]]]]]]]]; rewrite Eq; eapply Calls; eauto.
Qed.

(* Missing local bindings and pointer writes both conservatively select
   every storage cell. A precise list of targets is returned only when all
   local write addresses can be resolved from gamma. *)
Fixpoint write_targets hints gs : option(list term) := match hints with
  | []=>Some[] | UnknownWrite::_=>None
  | LocalWrite x::rest=>match get_local x gs,write_targets rest gs with
      | Some t,Some ts=>Some(t::ts)|_,_=>None end
  | CallSite _ _::rest=>write_targets rest gs end.
Lemma resolved_targets_cover_writes hints : forall gs ts rho env a,
  write_targets hints gs=Some ts -> env_matches rho gs env -> may_write hints env a ->
  exists t,In t ts /\ denote rho t=a.
Proof.
  induction hints as[|hint hints IH]; intros gs ts rho env a Targets Env Write; cbn in Targets.
  - destruct Write as[F|[x[F E]]]; contradiction.
  - destruct hint as[x| |fn es]; [|discriminate|].
    + destruct(get_local x gs)as[t|]eqn:Get; [|discriminate].
      destruct(write_targets hints gs)as[rest|]eqn:Rest; [|discriminate]. inversion Targets; subst ts.
      destruct Write as[[Eq|Any]|[y[[Eq|Y]Value]]]; try discriminate.
      * destruct(IH gs rest rho env a Rest Env(or_introl Any))as[u[Member Equal]]; exists u; split; [right; exact Member|exact Equal].
      * inversion Eq; subst y. exists t; split; [left; reflexivity|].
        pose proof(@get_local_sound rho gs env x t Env Get)as Bound; congruence.
      * destruct(IH gs rest rho env a Rest Env(or_intror(ex_intro _ y(conj Y Value))))as[u[Member Equal]]; exists u; split; [right; exact Member|exact Equal].
    + destruct Write as[[Eq|Any]|[y[[Eq|Y]Value]]]; try discriminate.
      * eapply IH; [exact Targets|exact Env|left; exact Any].
      * eapply IH; [exact Targets|exact Env|right; exists y; auto].
Qed.
Definition known_different (check:symcheck) ps a b := match a,b with
  | Lit x,Lit y=>negb(Nat.eqb x y)
  | _,_=>check ps(sprop_not(sprop_eq a b)) end.
Lemma known_different_sound rho check ps a b :
  symcheck_sound check -> Forall(fun P=>prop_meaning P rho)ps -> known_different check ps a b=true ->
  denote rho a<>denote rho b.
Proof.
  intros Sound Path Different; destruct a,b; cbn in Different|-*;
    try(exact(Sound _ _ Different rho Path)).
  apply negb_true_iff in Different; apply Nat.eqb_neq; exact Different.
Qed.
Definition select_havoc check s hints r := match r with
  | Storage c=>match write_targets hints(gamma(freeze s))with
      | None=>true
      | Some ts=>negb(forallb(fun t=>known_different check(pi(freeze s))(address c)t)ts) end
  | Predicate _ _=>false end.
Theorem unselected_storage_not_written pred nl rho check s w hints c :
  symcheck_sound check -> models pred nl rho s w -> select_havoc check s hints(Storage c)=false ->
  ~may_write hints(wenv w)(denote rho(address c)).
Proof.
  intros Sound[_[_[Env[Path NL]]]]Unselected Write.
  unfold select_havoc in Unselected; destruct(write_targets hints(gamma(freeze s)))as[ts|]eqn:Targets; [|discriminate].
  apply negb_false_iff in Unselected.
  destruct(@resolved_targets_cover_writes hints(gamma(freeze s))ts rho(wenv w)(denote rho(address c))Targets Env Write)
    as[t[Member Equal]].
  apply forallb_forall with(x:=t)in Unselected; [|exact Member].
  pose proof(@known_different_sound rho check(pi(freeze s))(address c)t Sound Path Unselected)as Different; apply Different; symmetry; exact Equal.
Qed.
Theorem analyzed_storage_scope pred nl specs rho check s w hints events hs :
  symcheck_sound check -> models pred nl rho s w ->
  Forall(describes_event pred nl specs rho(wenv w)hints)events ->
  (forall r,In r hs ->exists c,r=Storage c /\ calls_protect pred nl specs rho(wenv w)hints(denote rho(address c))) ->
  traced_heap_scope(select_havoc check s hints)pred rho w events hs.
Proof.
  intros Sound Model Summary Cells r Member; destruct(Cells r Member)as[c[-> Protected]].
  destruct(@summarized_preservation pred nl specs rho(wenv w)hints events(denote rho(address c))Summary Protected)
    as[StorageFrame Values].
  unfold traced_resource_scope; destruct(select_havoc check s hints(Storage c))eqn:Selected; [exact StorageFrame|].
  intros p Resource a Own.
  assert(a=denote rho(address c))as Equal.
  { destruct c as[a0 T[v|]]; cbn in Resource|-*; destruct Resource as[_[_ Foot]]; apply Foot,Own. }
  subst a; apply Values; eapply unselected_storage_not_written; eauto.
Qed.

Lemma no_calls_need_no_protection pred nl specs rho env hints a :
  (forall fn es,~In(CallSite fn es)hints) -> calls_protect pred nl specs rho env hints a.
Proof. intros Absent fn es values before consumed Site; exfalso; exact(Absent fn es Site). Qed.
Lemma writes_only_has_no_calls p : writes_only p=true ->forall fn es,~In(CallSite fn es)(effect_hints p).
Proof.
  induction p as[|loc lhs rhs T|loc fn args x T|a IHa b IHb|g a IHa b IHb]; cbn; intros Only id es.
  - tauto.
  - destruct lhs; cbn; intros[Eq|F]; discriminate||contradiction.
  - discriminate.
  - apply andb_true_iff in Only as[A B]; rewrite in_app_iff; intros[H|H]; [exact(IHa A id es H)|exact(IHb B id es H)].
  - apply andb_true_iff in Only as[A B]; rewrite in_app_iff; intros[H|H]; [exact(IHa A id es H)|exact(IHb B id es H)].
Qed.

Theorem source_loop_prefix_with_analysis pred nl impl rho cert check wu cu specs code loc kb kc select s initial
    invariant guard body n log Q final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) ->
  (forall r,In r(filter kb(h(freeze s))) ->exists c,r=Storage c /\
    calls_protect pred nl specs rho(wenv initial)(effect_hints body)(denote rho(address c))) ->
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
  eapply analyzed_storage_scope; [exact(program_solver Interfaces)|exact Model| |exact Cells].
  eapply prefix_effects_match_syntax; exact Effects.
Qed.
