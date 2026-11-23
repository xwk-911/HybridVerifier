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

From HybridQCP Require Import TaggedSourceTreeFootprints TaggedHeapRefinement TaggedHeapPartition RefiningHeapOrigin.
From HybridQCP Require Import TaggedSourceAnalysisExamples PartitionedSourceCallExamples SourceExamples RefiningPredicateExamples RefiningExplicitExamples.
From HybridQCP Require Import TaggedSourceRefinedScope.
Theorem source_written_private_refinement pred nl specs rho :
 tagged_tree_scoped_heap(select_havoc no_solver source_call_state(tagged_tree_write_hints source_writing_tree))
 pred nl specs rho(wenv source_call_world)source_writing_tree
 [Storage(Cell(Lit 2)1(Some(Lit 9)))](wmem source_call_world)(fun a=>a=2).
Proof.
 eapply tagged_scoped_heap_refines with(old:=[Storage(Cell(Lit 2)1 None)])(q:=fun a=>a=2).
 - constructor; [apply RRef_value|constructor].
 - exists(fun a=>a=2),(fun _=>False); split; [intros a Own F; contradiction|].
   split; [intro a; tauto|]; split.
   + split.
     * split; [discriminate|]; split; [exists(Some 9); reflexivity|intro a; reflexivity].
     * split.
       -- intros a Own; apply tagged_tree_call_free_protection,source_writing_tree_call_free.
       -- exact I.
   + intros a F; contradiction.
 - apply singleton_storage_heap; split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
Qed.
Example source_written_private_selected :
 select_havoc no_solver source_call_state(tagged_tree_write_hints source_writing_tree)(Storage(Cell(Lit 2)1 None))=true /\
 select_havoc no_solver source_call_state(tagged_tree_write_hints source_writing_tree)(Storage(Cell(Lit 2)1(Some(Lit 9))))=true.
Proof. split; reflexivity. Qed.
