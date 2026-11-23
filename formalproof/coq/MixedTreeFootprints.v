From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis.
Import ListNotations.
Set Implicit Arguments.

Definition mixed_tree_footprint_protected pred nl specs rho env body(p:permission) :=
  forall a,p a ->mixed_tree_call_protection pred nl specs rho env a body.
Fixpoint mixed_tree_scoped_heap selected pred nl specs rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      mixed_tree_footprint_protected pred nl specs rho env body p /\
      resource_write_scope selected env(mixed_tree_write_hints body)r p)
      (mixed_tree_scoped_heap selected pred nl specs rho env body rest)end.
Theorem mixed_tree_scope_from_syntax hs : forall selected pred nl specs impl rho guard body initial count after events p,
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->subperm p(wperm initial) ->
  mixed_tree_scoped_heap selected pred nl specs rho(wenv initial)body hs(wmem initial)p ->
  trace_scoped_heap selected pred rho(project_events events)hs(wmem initial)p.
Proof.
  induction hs as[|r hs IH]; intros selected pred nl specs impl rho guard body initial count after events p Prefix Sub Scope; [exact Scope|].
  destruct Scope as[pr[ph[D[J[[R[Calls Writes]]Rest]]]]].
  assert(subperm pr(wperm initial))as Sr by(intros a Own; apply Sub,J; auto).
  assert(subperm ph(wperm initial))as Sh by(intros a Own; apply Sub,J; auto).
  exists pr,ph; split; [exact D|]. split; [exact J|]. split.
  - split; [exact R|]. destruct r as[c|id args]; cbn in Writes|-*.
    + destruct(selected(Storage c))eqn:Chosen.
      * assert(pr(denote rho(address c)))as Own.
        { destruct c as[a T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot; reflexivity. }
        exact(proj1(@mixed_tree_prefix_calls_preserve pred nl specs impl rho guard body initial count after events
          (denote rho(address c))Prefix(Calls _ Own)(Sr _ Own))).
      * intros a Own; exact(proj1(@mixed_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events
          a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
    + intros a Own; exact(proj1(@mixed_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events
        a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
  - eapply IH; [exact Prefix|exact Sh|exact Rest].
Qed.

(* Storage write scope is computed, rather than supplied by the caller.
   Opaque predicates still need their chosen footprint to be unwritten.
   Both obligations are on the initial separating witness only. *)
Fixpoint mixed_tree_analyzed_heap pred nl specs rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      mixed_tree_footprint_protected pred nl specs rho env body p /\
      match r with Storage _=>True|Predicate _ _=>footprint_unwritten env(mixed_tree_write_hints body)p end)
      (mixed_tree_analyzed_heap pred nl specs rho env body rest)end.
Theorem mixed_tree_analyzed_scope hs : forall pred nl specs rho check s initial body p,
  symcheck_sound check ->models pred nl rho s initial ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body hs(wmem initial)p ->
  mixed_tree_scoped_heap(select_havoc check s(mixed_tree_write_hints body))pred nl specs rho(wenv initial)body hs(wmem initial)p.
Proof.
  induction hs as[|r hs IH]; intros pred nl specs rho check s initial body p Sound Model Heap; [exact Heap|].
  destruct Heap as[pr[ph[D[J[[R[Calls Writes]]Rest]]]]].
  exists pr,ph; split; [exact D|]. split; [exact J|]. split.
  - split; [exact R|]. split; [exact Calls|]. destruct r as[c|id args]; [|exact Writes].
    unfold resource_write_scope; destruct(select_havoc check s(mixed_tree_write_hints body)(Storage c))eqn:Selected; [exact I|].
    intros a Own; assert(a=denote rho(address c))as->.
    { destruct c as[a0 T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot,Own. }
    eapply unselected_storage_not_written; eassumption.
  - eapply IH; eassumption.
Qed.
Theorem mixed_tree_analyzed_seed pred nl specs impl rho check guard body initial count after events s n keep p :
  symcheck_sound check ->predicates_local pred ->
  mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->subperm p(wperm initial) ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter keep(h(freeze s)))(wmem initial)p ->
  seed_realizes pred nl rho n(fst(loop_seed keep(select_havoc check s(mixed_tree_write_hints body))s n))
    (snd(loop_seed keep(select_havoc check s(mixed_tree_write_hints body))s n))after.
Proof.
  intros Sound Local Prefix Model Bound Sub Heap; eapply mixed_tree_seed_from_footprints;
    [exact Local|exact Prefix|exact Model|exact Bound|exact Sub|].
  eapply mixed_tree_scope_from_syntax; [exact Prefix|exact Sub|].
  eapply mixed_tree_analyzed_scope; eassumption.
Qed.

Theorem source_mixed_prefixes_from_syntax pred nl specs impl rho cert check loc kb kc select run s initial
    invariant guard body n po log Q final :
  symcheck_sound check ->policy_sound pred cert ->predicates_local pred ->selector_scoped select ->
  (forall fn,mixed_declared_contract pred nl impl fn(mprivate(specs fn))(mrequires(specs fn))(mensures(specs fn))) ->
  functions_preserve_finiteness impl ->body_keeps_log run ->
  body_sound pred nl run(mixed_tree_vars specs body)(mixed_tree_ready_safe pred nl specs impl body)
    (fun rho w after=>mixed_tree_runs impl rho w body after) ->
  models pred nl rho s initial ->heap_wf(freeze s) ->bounded_state n s ->finite_world initial ->
  below n(mixed_tree_vars specs body) ->below n(hformula_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  (forall next,preserves_log(Q next)) ->
  mixed_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter kb(h(freeze s)))(wmem initial)po ->
  mixed_exec_loop_with pred nl cert check kb kc(select_havoc check s(mixed_tree_write_hints body))select loc run s invariant guard n log Q=(true,final) ->
  log_valid pred nl final ->
  forall count reached,body_prefix(fun rho w after=>mixed_tree_runs impl rho w body after)rho guard initial count reached ->
    mixed_cutpoint pred nl rho invariant guard reached /\
    (exists events,mixed_tree_effect_prefix pred nl specs impl rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->mixed_tree_ready_safe pred nl specs impl body rho reached.
Proof.
  intros Sound Policy Local Select Contracts Finite Keep Body Model Wf Bound Fin Bb Bi Bg Sub Qkeep Heap Run Valid.
  eapply source_mixed_prefixes_from_effects; try eassumption.
  intros count reached events Prefix; eapply mixed_tree_scope_from_syntax; [exact Prefix|exact Sub|].
  eapply mixed_tree_analyzed_scope; eassumption.
Qed.

Theorem mixed_tree_cache_from_syntax pred nl specs impl rho guard body initial count after events hs :
  predicates_local pred ->mixed_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  (forall r,In r hs ->exists p,subperm p(wperm initial) /\resource_meaning pred rho r(wmem initial)p /\
    mixed_tree_footprint_protected pred nl specs rho(wenv initial)body p /\
    footprint_unwritten(wenv initial)(mixed_tree_write_hints body)p) ->
  Forall(fun r=>holds_in(resource_meaning pred rho r)after)hs.
Proof.
  intros Local Prefix Cache; eapply mixed_tree_cache_from_footprints; [exact Local|exact Prefix|].
  intros r Member; destruct(Cache r Member)as[p[Sub[R[Calls Writes]]]].
  exists p; split; [exact Sub|]. split; [exact R|]. intros a Own.
  exact(proj1(@mixed_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events a
    Prefix(Calls a Own)(Writes a Own)(Sub a Own))).
Qed.
