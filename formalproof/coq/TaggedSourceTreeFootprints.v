From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec StorageShape
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit TracedLoopExit LoopAfter
  EffectAnalysis OwnedCallAnalysis FootprintFrames DeclarationCPS FiniteExecution
  LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop StructuredEffects StructuredFrames
  StructuredPrefixAnalysis StructuredAnalysis MixedAssertions MixedTemplateCall MixedProgram MixedTree
  MixedTreeEffects MixedTreeFrames MixedPrefixEffects MixedLoopRules MixedLoopPrefixes MixedTreeAnalysis.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeEffects TaggedSourceTreeFrames PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTreeAnalysis.
Import ListNotations.
Set Implicit Arguments.

Definition tagged_tree_footprint_protected pred nl specs rho env body(p:permission) :=
  forall a,p a ->tagged_tree_call_protection pred nl specs rho env a body.
Fixpoint tagged_tree_scoped_heap selected pred nl specs rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      tagged_tree_footprint_protected pred nl specs rho env body p /\
      resource_write_scope selected env(tagged_tree_write_hints body)r p)
      (tagged_tree_scoped_heap selected pred nl specs rho env body rest)end.
Theorem tagged_tree_scope_from_syntax hs : forall selected pred nl specs impl rho guard body initial count after events p,
  tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->subperm p(wperm initial) ->
  tagged_tree_scoped_heap selected pred nl specs rho(wenv initial)body hs(wmem initial)p ->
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
        exact(proj1(@tagged_tree_prefix_calls_preserve pred nl specs impl rho guard body initial count after events
          (denote rho(address c))Prefix(Calls _ Own)(Sr _ Own))).
      * intros a Own; exact(proj1(@tagged_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events
          a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
    + intros a Own; exact(proj1(@tagged_tree_prefix_writes_preserve pred nl specs impl rho guard body initial count after events
        a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
  - eapply IH; [exact Prefix|exact Sh|exact Rest].
Qed.

(* Storage write scope is computed, rather than supplied by the caller.
   Opaque predicates still need their chosen footprint to be unwritten.
   Both obligations are on the initial separating witness only. *)
Fixpoint tagged_tree_analyzed_heap pred nl specs rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      tagged_tree_footprint_protected pred nl specs rho env body p /\
      match r with Storage _=>True|Predicate _ _=>footprint_unwritten env(tagged_tree_write_hints body)p end)
      (tagged_tree_analyzed_heap pred nl specs rho env body rest)end.
Theorem tagged_tree_analyzed_scope hs : forall pred nl specs rho check s initial body p,
  symcheck_sound check ->models pred nl rho s initial ->
  tagged_tree_analyzed_heap pred nl specs rho(wenv initial)body hs(wmem initial)p ->
  tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho(wenv initial)body hs(wmem initial)p.
Proof.
  induction hs as[|r hs IH]; intros pred nl specs rho check s initial body p Sound Model Heap; [exact Heap|].
  destruct Heap as[pr[ph[D[J[[R[Calls Writes]]Rest]]]]].
  exists pr,ph; split; [exact D|]. split; [exact J|]. split.
  - split; [exact R|]. split; [exact Calls|]. destruct r as[c|id args]; [|exact Writes].
    unfold resource_write_scope; destruct(select_havoc check s(tagged_tree_write_hints body)(Storage c))eqn:Selected; [exact I|].
    intros a Own; assert(a=denote rho(address c))as->.
    { destruct c as[a0 T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot,Own. }
    eapply unselected_storage_not_written; eassumption.
  - eapply IH; eassumption.
Qed.
Theorem tagged_tree_analyzed_seed pred nl specs impl rho check guard body initial count after events s n keep p :
  symcheck_sound check ->predicates_local pred ->
  tagged_tree_effect_prefix pred nl specs impl rho guard body initial count after events ->
  models pred nl rho s initial ->bounded_state n s ->subperm p(wperm initial) ->
  tagged_tree_analyzed_heap pred nl specs rho(wenv initial)body(filter keep(h(freeze s)))(wmem initial)p ->
  seed_realizes pred nl rho n(fst(loop_seed keep(select_havoc check s(tagged_tree_write_hints body))s n))
    (snd(loop_seed keep(select_havoc check s(tagged_tree_write_hints body))s n))after.
Proof.
  intros Sound Local Prefix Model Bound Sub Heap; eapply tagged_tree_seed_from_footprints;
    [exact Local|exact Prefix|exact Model|exact Bound|exact Sub|].
  eapply tagged_tree_scope_from_syntax; [exact Prefix|exact Sub|].
  eapply tagged_tree_analyzed_scope; eassumption.
Qed.

Lemma tagged_call_free_storage_analyzed hs :forall pred nl specs rho env body m p,
 Forall(fun r=>match r with Storage _=>True|Predicate _ _=>False end)hs ->
 tagged_tree_call_free body ->heap_meaning pred rho hs m p ->
 tagged_tree_analyzed_heap pred nl specs rho env body hs m p.
Proof.
 induction hs as[|r hs IH]; intros pred nl specs rho env body m p StorageOnly Free Heap; [exact Heap|].
 inversion StorageOnly as[|rr rest IsStorage RestStorage]; subst.
 destruct Heap as[pr[ph[D[J[R Rest]]]]].
 exists pr,ph; split; [exact D|]; split; [exact J|]; split.
 - split; [exact R|]; split.
   + intros a Own; apply tagged_tree_call_free_protection,Free.
   + destruct r; [exact I|contradiction].
 - eapply IH; eassumption.
Qed.
