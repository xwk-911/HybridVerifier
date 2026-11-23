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

From HybridQCP Require Import TaggedSourceTreeFootprints.
Lemma resource_write_scope_restrict selected env hints r p frame :
 subperm p frame ->resource_write_scope selected env hints r frame ->resource_write_scope selected env hints r p.
Proof.
 intros Sub Scope; destruct r as[c|id args]; cbn in *.
 - destruct(selected(Storage c)); [exact I|]. intros a Own; apply Scope,Sub,Own.
 - intros a Own; apply Scope,Sub,Own.
Qed.
Theorem tagged_scoped_heap_from_owned_frame hs :forall selected pred nl specs rho env body m p frame,
 heap_meaning pred rho hs m p ->subperm p frame ->
 tagged_tree_footprint_protected pred nl specs rho env body frame ->
 (forall r,In r hs ->resource_write_scope selected env(tagged_tree_write_hints body)r frame) ->
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m p.
Proof.
 induction hs as[|r hs IH]; intros selected pred nl specs rho env body m p frame Heap Sub Calls Writes; [exact Heap|].
 destruct Heap as[pr[ph[D[J[R Rest]]]]].
 assert(subperm pr frame)as Sr by(intros a Own; apply Sub,J; auto).
 assert(subperm ph frame)as Sh by(intros a Own; apply Sub,J; auto).
 exists pr,ph; split; [exact D|]; split; [exact J|]; split.
 - split; [exact R|]; split.
   + intros a Own; apply Calls,Sr,Own.
   + eapply resource_write_scope_restrict; [exact Sr|apply Writes; left; reflexivity].
 - eapply IH; [exact Rest|exact Sh|exact Calls|]. intros rr Member; apply Writes; right; exact Member.
Qed.
Corollary tagged_scoped_heap_from_unwritten_frame selected pred nl specs rho env body hs m p frame :
 heap_meaning pred rho hs m p ->subperm p frame ->
 tagged_tree_footprint_protected pred nl specs rho env body frame ->
 footprint_unwritten env(tagged_tree_write_hints body)frame ->
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m p.
Proof.
 intros Heap Sub Calls Writes; eapply tagged_scoped_heap_from_owned_frame; try eassumption.
 intros r Member; destruct r as[c|id args]; cbn; [destruct(selected(Storage c)); [exact I|exact Writes]|exact Writes].
Qed.
From HybridQCP Require Import TaggedSourceSyntaxResources HybridCallBoundary PartitionedTaggedSource.
Theorem tagged_syntax_resources_from_protected_frame pred nl specs check config rho s w n loc body frame :
 tagged_modified(config loc s)=select_havoc check s(tagged_tree_write_hints body) ->
 subperm frame(wperm w) ->
 tagged_tree_analyzed_heap pred nl specs rho(wenv w)body(filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem w)frame ->
 private_resources pred rho w(tagged_private(config loc s))frame ->
 (forall rho1,agrees_below n rho rho1 ->tagged_tree_footprint_protected pred nl specs rho1(wenv w)body frame) ->
 footprint_unwritten(wenv w)(tagged_tree_write_hints body)frame ->
 tagged_syntax_loop_resources pred nl specs check config rho s w n loc body.
Proof.
 intros Selected Sub Heap Private Calls Writes.
 split; [exact Selected|]; exists frame; split; [exact Sub|]; split; [exact Heap|].
 intros rho1 residual private Agree Original Residual PrivateSub.
 assert(subperm private frame)as Included.
 { eapply filtered_heap_is_private; [exact Private|exact Original]. }
 split; [exact Included|].
 eapply tagged_scoped_heap_from_unwritten_frame; [exact Residual|exact Included|apply Calls,Agree|exact Writes].
Qed.
Definition keep_literal_cell a r :=match r with
 |Storage c=>match address c with Lit b=>Nat.eqb a b|_=>false end
 |Predicate _ _=>false end.
Lemma keep_literal_cell_protected pred rho w a frame :
 frame a ->private_resources pred rho w(keep_literal_cell a)frame.
Proof.
 intros Own r p Selected Meaning; destruct r as[[t T value]|id args]; try discriminate.
 destruct t; try discriminate.
 cbn in Selected; apply Nat.eqb_eq in Selected; subst n.
 intros x InP; destruct value; cbn in Meaning; destruct Meaning as[_[_ Foot]].
 - apply Foot in InP; subst x; exact Own.
 - apply Foot in InP; subst x; exact Own.
Qed.
