From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS CallArguments SourceCall ProgramExec
  HybridContracts HybridInstantiation HybridCallBoundary HybridProgram HybridEffects HybridHavoc
  LoopPrefixes HybridLoopEffects Havoc SourceLoop FramedLoopPrefixes EffectAnalysis OwnedCallAnalysis TracedLoopExit LoopAfter HavocExit.
Import ListNotations.
Set Implicit Arguments.

(* These are proof witnesses on the SAME separating decomposition as H.
   They do not require a predicate to have a unique possible footprint,
   and they add no state component or executable CPS operation. *)
Definition footprint_protected pred nl specs rho env hints (p : permission) :=
  forall a,p a -> owned_calls_protect pred nl specs rho env hints a.
Definition footprint_unwritten env hints (p : permission) :=
  forall a,p a -> ~may_write hints env a.
Definition resource_write_scope (selected : resource -> bool) env hints r p :=
  match r with
  | Storage _ => if selected r then True else footprint_unwritten env hints p
  | Predicate _ _ => footprint_unwritten env hints p end.
Fixpoint scoped_heap selected pred nl specs rho env hints hs : SL := match hs with
  | [] => emp
  | r::rest => sep
      (fun m p=>resource_meaning pred rho r m p /\
        footprint_protected pred nl specs rho env hints p /\ resource_write_scope selected env hints r p)
      (scoped_heap selected pred nl specs rho env hints rest) end.
Lemma scoped_heap_erases hs : forall selected pred nl specs rho env hints m p,
  scoped_heap selected pred nl specs rho env hints hs m p -> heap_meaning pred rho hs m p.
Proof.
  induction hs as[|r hs IH]; intros selected pred nl specs rho env hints m p Heap; [exact Heap|].
  destruct Heap as[pr[ph[D[J[[R Scope]H]]]]]; exists pr,ph; split; [exact D|]. split; [exact J|]. split; [exact R|].
  eapply IH; exact H.
Qed.

Theorem owned_footprint_frame pred nl specs impl rho guard body count initial after events F p :
  assertion_local F -> hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  subperm p(wperm initial) -> footprint_protected pred nl specs rho(wenv initial)(effect_hints body)p ->
  footprint_unwritten(wenv initial)(effect_hints body)p -> F(wmem initial)p ->
  subperm p(wperm after) /\ F(wmem after)p.
Proof.
  intros Local Prefix Sub Protect Away Meaning.
  pose proof(prefix_effects_match_syntax Prefix)as Summary.
  pose proof(proj1(hybrid_prefix_preserves Prefix))as Frame.
  assert(forall a,p a -> wperm after a /\ wmem initial a=wmem after a)as Preserved.
  { intros a Own.
    destruct(@owned_call_prefix_preserves pred nl specs impl rho guard body count initial after events a
      Prefix(Protect a Own)(Sub a Own))as[Storage Owned].
    apply(traced_memory Frame); [exact(Sub a Own)|].
    eapply storage_and_write_bounds_preserve; [exact Summary|exact Storage|exact(Away a Own)]. }
  split; [intros a Own; exact(proj1(Preserved a Own))|].
  eapply Local; [intros a Own; exact(proj2(Preserved a Own))|exact Meaning].
Qed.

Theorem scoped_heap_after_prefix hs : forall selected pred nl specs impl rho guard body count initial after events p,
  predicates_local pred -> hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  subperm p(wperm initial) ->
  scoped_heap selected pred nl specs rho(wenv initial)(effect_hints body)hs(wmem initial)p ->
  subperm p(wperm after) /\ havoc_heap_meaning selected pred rho hs(wmem after)p.
Proof.
  induction hs as[|r hs IH]; intros selected pred nl specs impl rho guard body count initial after events p Local Prefix Sub Heap.
  - split; [intros a Own; exfalso; exact(Heap a Own)|exact Heap].
  - destruct Heap as[pr[ph[D[J[[R[Protect Away]]H]]]]].
    assert(subperm pr(wperm initial))as Sr by(intros a Own; apply Sub,J; auto).
    assert(subperm ph(wperm initial))as Sh by(intros a Own; apply Sub,J; auto).
    assert(subperm pr(wperm after) /\ havoc_resource_meaning selected pred rho r(wmem after)pr)as Rafter.
    { destruct r as[c|id args].
      - cbn in Away; destruct(selected(Storage c))eqn:Selected.
        + assert(pr(denote rho(address c)))as Own.
          { destruct c as[a T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot; reflexivity. }
          destruct(@owned_call_prefix_preserves pred nl specs impl rho guard body count initial after events
            (denote rho(address c))Prefix(Protect _ Own)(Sr _ Own))as[Storage StillOwned].
          eapply traced_changed_resource; [exact(proj2(hybrid_prefix_preserves Prefix))|exact Selected|exact Storage|exact Sr|exact R].
        + destruct(@owned_footprint_frame pred nl specs impl rho guard body count initial after events
            (resource_meaning pred rho(Storage c))pr(@resource_local pred rho _ Local)Prefix Sr Protect Away R)as[Sub' R'].
          split; [exact Sub'|]. destruct c as[a T[v|]]; cbn; [rewrite Selected|]; exact R'.
      - exact(@owned_footprint_frame pred nl specs impl rho guard body count initial after events
          (resource_meaning pred rho(Predicate id args))pr(@resource_local pred rho _ Local)Prefix Sr Protect Away R). }
    destruct Rafter as[Pr Ra].
    destruct(IH selected pred nl specs impl rho guard body count initial after events ph Local Prefix Sh H)as[Ph Ha].
    split; [intros a Own; apply J in Own; destruct Own; auto|].
    exists pr,ph; split; [exact D|]. split; [exact J|]. split; assumption.
Qed.

Theorem scoped_loop_body_seed pred nl specs impl rho guard body count initial after events s n keep selected p :
  predicates_local pred -> hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  models pred nl rho s initial -> bounded_state n s -> subperm p(wperm initial) ->
  scoped_heap selected pred nl specs rho(wenv initial)(effect_hints body)(filter keep(h(freeze s)))(wmem initial)p ->
  exists rho',agrees_below n rho rho' /\ n<=snd(loop_seed keep selected s n) /\
    models pred nl rho'(fst(loop_seed keep selected s n))after /\
    heap_wf(freeze(fst(loop_seed keep selected s n))) /\
    bounded_state(snd(loop_seed keep selected s n))(fst(loop_seed keep selected s n)).
Proof.
  intros Local Prefix Model Bound Sub Scope.
  destruct(@scoped_heap_after_prefix(filter keep(h(freeze s)))selected pred nl specs impl rho guard body count
    initial after events p Local Prefix Sub Scope)as[Sub' Shape].
  apply(@loop_seed_sound keep selected pred nl rho s n after p Bound Sub' Shape).
  - unfold env_matches; rewrite(traced_environment(proj1(hybrid_prefix_preserves Prefix))). exact(proj1(proj2(proj2 Model))).
  - exact(proj1(proj2(proj2(proj2 Model)))).
Qed.

(* All retained resources may be general local predicates. The effect
   obligation is checked on one initial separating footprint witness,
   rather than postulated at every future loop cutpoint. *)
Theorem source_loop_prefix_with_footprints pred nl impl rho cert check wu cu specs code loc kb kc selected select s initial
    invariant guard body n log Q final p :
  hybrid_interfaces pred nl cert check wu cu specs impl -> selector_scoped select ->
  models pred nl rho s initial -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) -> below n(hybrid_program_vars specs body) ->
  (forall next,preserves_log(Q next)) -> subperm p(wperm initial) ->
  scoped_heap selected pred nl specs rho(wenv initial)(effect_hints body)(filter kb(h(freeze s)))(wmem initial)p ->
  exec_source_loop pred nl cert check wu cu specs code loc kb kc selected select s invariant guard body n log Q=(true,final) ->
  log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after,while_prefix impl rho guard body count initial after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning pred nl rho after invariant pc) /\
    exists events,hybrid_effect_prefix pred nl specs impl rho guard body count initial after events.
Proof.
  intros Interfaces Select Model Wf Bound Bi Bg Bb Keep Sub Scope Run Valid.
  eapply source_loop_prefix_from_seeds; try eassumption.
  intros count reached events Prefix.
  eapply scoped_loop_body_seed; [exact(program_predicates Interfaces)|exact Prefix|exact Model|exact Bound|exact Sub|exact Scope].
Qed.

(* H? is a conjunction, not a separating conjunction: each cache has its
   OWN witness. No disjointness with H or other caches is assumed here. *)
Theorem optimistic_cache_after_prefix pred nl specs impl rho guard body count initial after events hs :
  predicates_local pred -> hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  (forall r,In r hs ->exists p,subperm p(wperm initial) /\ resource_meaning pred rho r(wmem initial)p /\
    footprint_protected pred nl specs rho(wenv initial)(effect_hints body)p /\
    footprint_unwritten(wenv initial)(effect_hints body)p) ->
  Forall(fun r=>holds_in(resource_meaning pred rho r)after)hs.
Proof.
  intros Local Prefix Cache; apply Forall_forall; intros r Member.
  destruct(Cache r Member)as[p[Sub[R[Protect Away]]]].
  exists p; eapply owned_footprint_frame; [apply resource_local,Local|exact Prefix|exact Sub|exact Protect|exact Away|exact R].
Qed.

(* Exit reconstruction uses the same chosen ordinary footprint and separate
   witnesses for H?. It does not quantify over incompatible alternative
   decompositions of an opaque predicate. *)
Theorem reconstruct_exit_with_footprints pred nl specs impl rho check selected s invariant guard body count n
    initial consumed after events pc po log Q final :
  predicates_local pred -> symcheck_sound check ->
  symbolic_models pred rho(freeze s)(transfer initial consumed) -> heap_wf(freeze s) -> bounded_state n s ->
  below n(hybrid_vars invariant) -> below n(cexpr_vars guard) ->
  hybrid_effect_prefix pred nl specs impl rho guard body count initial after events ->
  subperm po(wperm initial) ->
  scoped_heap selected pred nl specs rho(wenv initial)(effect_hints body)(h(freeze s))(wmem initial)po ->
  (forall r,In r(surviving_cache check selected s) ->exists p,
    subperm p(wperm initial) /\ resource_meaning pred rho r(wmem initial)p /\
    footprint_protected pred nl specs rho(wenv initial)(effect_hints body)p /\
    footprint_unwritten(wenv initial)(effect_hints body)p) ->
  hybrid_meaning pred nl rho after invariant pc -> subperm pc(wperm after) -> disjoint pc po ->
  cevaluates rho after guard 0 -> (forall next,preserves_log(Q next)) ->
  reconstruct_loop_exit check selected s invariant guard n log Q=(true,final) -> log_valid pred nl final ->
  program_post pred nl rho n after Q.
Proof.
  intros Local Sound Symbolic Wf Bound Bi Bg Prefix Subo Scope Cache Inv Subc Separate Guard Keep Run Valid.
  destruct(@scoped_heap_after_prefix(h(freeze s))selected pred nl specs impl rho guard body count initial after events po
    Local Prefix Subo Scope)as[Sub' Shape].
  assert(models pred nl rho(havoc_exit_base check selected s)after)as Base.
  { destruct Symbolic as[_[_[Env Path]]].
    split; [exists(fun _=>False); split; intros a F; contradiction|]. split.
    - eapply optimistic_cache_after_prefix; [exact Local|exact Prefix|exact Cache].
    - split.
      + unfold env_matches; rewrite(traced_environment(proj1(hybrid_prefix_preserves Prefix))); exact Env.
      + split; [exact Path|constructor]. }
  destruct(@exit_seed_realizes pred nl rho check selected s n after po Wf Bound Base Shape Sub')
    as[rho1[Agree[Le[Model[Wf1[Bound1 Heap1]]]]]].
  assert(hybrid_meaning pred nl rho1 after invariant pc)as Inv1.
  { apply(@hybrid_meaning_agree invariant pred nl rho rho1 after pc(bounded_agreement Bi Agree)); exact Inv. }
  assert(cevaluates rho1 after guard 0)as Guard1.
  { eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]. }
  unfold reconstruct_loop_exit in Run; destruct(loop_exit_seed check selected s n)as[base next]; cbn in Le,Model,Wf1,Bound1,Heap1.
  apply(@program_post_weaken pred nl rho rho1 n next after Q Agree Le).
  exact(@produce_exit_guarded_sound pred nl rho1 check base after invariant guard next po pc log Q final
    Sound Model Wf1 Bound1(@below_mono _ _ _ Le Bi)(@below_mono _ _ _ Le Bg)Heap1 Sub' Inv1 Subc
    Separate Guard1 Keep Run Valid).
Qed.
