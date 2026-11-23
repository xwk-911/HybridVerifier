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
From HybridQCPWork Require Import SupportedObservedTreeEffects SupportedObservedTreeAnalysis.
Import ListNotations.
Set Implicit Arguments.

Definition supported_tree_footprint_protected pred nl demand pre rho env body(p:permission) :=
  forall a,p a ->supported_tree_call_protection pred nl demand pre rho env a body.
Fixpoint supported_tree_scoped_heap selected pred nl demand pre rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      supported_tree_footprint_protected pred nl demand pre rho env body p /\
      resource_write_scope selected env(tagged_tree_write_hints body)r p)
      (supported_tree_scoped_heap selected pred nl demand pre rho env body rest)end.
Theorem supported_tree_scope_from_syntax hs : forall selected pred nl demand pre impl rho guard body initial count after events p,
  supported_tree_effect_prefix pred nl demand pre impl rho guard body initial count after events ->subperm p(wperm initial) ->
  supported_tree_scoped_heap selected pred nl demand pre rho(wenv initial)body hs(wmem initial)p ->
  trace_scoped_heap selected pred rho(project_events events)hs(wmem initial)p.
Proof.
  induction hs as[|r hs IH]; intros selected pred nl demand pre impl rho guard body initial count after events p Prefix Sub Scope; [exact Scope|].
  destruct Scope as[pr[ph[D[J[[R[Calls Writes]]Rest]]]]].
  assert(subperm pr(wperm initial))as Sr by(intros a Own; apply Sub,J; auto).
  assert(subperm ph(wperm initial))as Sh by(intros a Own; apply Sub,J; auto).
  exists pr,ph; split; [exact D|]. split; [exact J|]. split.
  - split; [exact R|]. destruct r as[c|id args]; cbn in Writes|-*.
    + destruct(selected(Storage c))eqn:Chosen.
      * assert(pr(denote rho(address c)))as Own.
        { destruct c as[a T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot; reflexivity. }
        exact(proj1(@supported_tree_prefix_calls_preserve pred nl demand pre impl rho guard body initial count after events
          (denote rho(address c))Prefix(Calls _ Own)(Sr _ Own))).
      * intros a Own; exact(proj1(@supported_tree_prefix_writes_preserve pred nl demand pre impl rho guard body initial count after events
          a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
    + intros a Own; exact(proj1(@supported_tree_prefix_writes_preserve pred nl demand pre impl rho guard body initial count after events
        a Prefix(Calls a Own)(Writes a Own)(Sr a Own))).
  - eapply IH; [exact Prefix|exact Sh|exact Rest].
Qed.

(* Storage write scope is computed, rather than supplied by the caller.
   Opaque predicates still need their chosen footprint to be unwritten.
   Both obligations are on the initial separating witness only. *)
Fixpoint supported_tree_analyzed_heap pred nl demand pre rho env body hs : SL := match hs with
  | []=>emp
  | r::rest=>sep(fun m p=>resource_meaning pred rho r m p /\
      supported_tree_footprint_protected pred nl demand pre rho env body p /\
      match r with Storage _=>True|Predicate _ _=>footprint_unwritten env(tagged_tree_write_hints body)p end)
      (supported_tree_analyzed_heap pred nl demand pre rho env body rest)end.
Theorem supported_tree_analyzed_scope hs : forall pred nl demand pre rho check s initial body p,
  symcheck_sound check ->models pred nl rho s initial ->
  supported_tree_analyzed_heap pred nl demand pre rho(wenv initial)body hs(wmem initial)p ->
  supported_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl demand pre rho(wenv initial)body hs(wmem initial)p.
Proof.
  induction hs as[|r hs IH]; intros pred nl demand pre rho check s initial body p Sound Model Heap; [exact Heap|].
  destruct Heap as[pr[ph[D[J[[R[Calls Writes]]Rest]]]]].
  exists pr,ph; split; [exact D|]. split; [exact J|]. split.
  - split; [exact R|]. split; [exact Calls|]. destruct r as[c|id args]; [|exact Writes].
    unfold resource_write_scope; destruct(select_havoc check s(tagged_tree_write_hints body)(Storage c))eqn:Selected; [exact I|].
    intros a Own; assert(a=denote rho(address c))as->.
    { destruct c as[a0 T[v|]]; cbn in R|-*; destruct R as[_[_ Foot]]; apply Foot,Own. }
    eapply unselected_storage_not_written; eassumption.
  - eapply IH; eassumption.
Qed.
