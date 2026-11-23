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
From HybridQCP Require Import TaggedSourceAnalysisExamples TaggedSourceSyntaxResources PartitionedSourceCallExamples SourceExamples RefiningPredicateExamples RefiningExplicitExamples AssignmentCPS.
From HybridQCP Require Import TaggedSourceResidualProtection.
From HybridQCP Require Import TaggedSourceEntryResources.
From HybridQCP Require Import HybridCallBoundary PartitionedTaggedSource.

Theorem tagged_entry_resources_storage_call_free pred nl specs check config rho s w n loc body frame :
 symcheck_sound check -> models pred nl rho s w ->
 tagged_modified(config loc s)=select_havoc check s(tagged_tree_write_hints body) ->
 subperm frame(wperm w) ->
 Forall(fun r=>match r with Storage _=>True|Predicate _ _=>False end)
   (filter(tagged_keep_body(config loc s))(h(freeze s))) ->
 heap_meaning pred rho(filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem w)frame ->
 private_resources pred rho w(tagged_private(config loc s))frame ->
 Forall(fun r=>match r with Storage _=>True|Predicate _ _=>False end)
   (h(freeze(selected_private_context(tagged_private(config loc s))s))) ->
 tagged_tree_call_free body ->
 tagged_entry_loop_resources pred nl specs check config rho s w n loc body.
Proof.
 intros Sound Model Selected Sub BodyStorage BodyHeap PrivatePolicy PrivateStorage Free.
 split; [exact Selected|]. exists frame; split; [exact Sub|]; split.
 - apply tagged_call_free_storage_analyzed; assumption.
 - split; [exact PrivatePolicy|]. intros private Heap.
   eapply tagged_tree_analyzed_scope; [exact Sound|exact Model|].
   apply tagged_call_free_storage_analyzed; assumption.
Qed.

Definition source_retained_written_config :tagged_loop_configuration :=fun _ st=>
 TaggedLoopOptions(keep_literal_cell 2)(fun _=>true)
 (select_havoc no_solver st(tagged_tree_write_hints source_writing_tree))(keep_literal_cell 2).
Theorem source_retained_written_entry_certificate pred nl specs rho n loc :
 tagged_entry_loop_resources pred nl specs no_solver source_retained_written_config rho source_call_state source_call_world n loc source_writing_tree.
Proof.
 apply tagged_entry_resources_storage_call_free with(frame:=fun a=>a=2).
 - exact no_solver_sound.
 - apply source_call_initial_model.
 - reflexivity.
 - intros a Own; right; exact Own.
 - repeat constructor.
 - change(heap_meaning pred rho[Storage(Cell(Lit 2)1(Some(Lit 9)))](wmem source_call_world)(fun a=>a=2)).
   apply singleton_storage_heap; split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
 - apply keep_literal_cell_protected; reflexivity.
 - repeat constructor.
 - exact source_writing_tree_call_free.
Qed.

Theorem tagged_entry_resources_protected_frame pred nl specs check config rho s w n loc body frame :
 tagged_modified(config loc s)=select_havoc check s(tagged_tree_write_hints body) ->
 subperm frame(wperm w) ->
 tagged_tree_analyzed_heap pred nl specs rho(wenv w)body
   (filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem w)frame ->
 private_resources pred rho w(tagged_private(config loc s))frame ->
 tagged_tree_footprint_protected pred nl specs rho(wenv w)body frame ->
 (forall r,In r(h(freeze(selected_private_context(tagged_private(config loc s))s))) ->
   resource_write_scope(select_havoc check s(tagged_tree_write_hints body))
     (wenv w)(tagged_tree_write_hints body)r frame) ->
 tagged_entry_loop_resources pred nl specs check config rho s w n loc body.
Proof.
 intros Selected Sub Analyzed Policy Calls Writes.
 split; [exact Selected|]. exists frame; split; [exact Sub|]; split; [exact Analyzed|].
 split; [exact Policy|]. intros private Heap.
 eapply tagged_scoped_heap_from_owned_frame; [exact Heap| |exact Calls|exact Writes].
 eapply filtered_heap_is_private; [exact Policy|exact Heap].
Qed.
