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

From HybridQCP Require Import SourceExamples AssignmentCPS PartitionedSourceCallExamples HybridInstantiation RecursiveSourcePreparationExamples.
From HybridQCP Require Import TaggedSourceTreeFootprints.
Definition source_writing_tree :=TProgram(PAssign 99(LocalLvalue 0)(CAtom(EValue(Lit 11)))1).
Example source_writing_tree_call_free :tagged_tree_call_free source_writing_tree.
Proof. intros fn es [Bad|[]]; discriminate. Qed.
Example source_writing_tree_havocs_written_cell :
 select_havoc no_solver source_call_state(tagged_tree_write_hints source_writing_tree)(Storage(Cell(Lit 2)1(Some(Lit 9))))=true.
Proof. reflexivity. Qed.
Example source_writing_tree_preserves_other_cell :
 select_havoc no_solver source_call_state(tagged_tree_write_hints source_writing_tree)(Storage(Cell(Lit 1)0(Some(Lit 7))))=false.
Proof. reflexivity. Qed.
Theorem source_writing_tree_nonempty_analysis pred nl specs rho :
 exists frame,subperm frame(wperm source_call_world) /\
 tagged_tree_analyzed_heap pred nl specs rho(wenv source_call_world)source_writing_tree
 (h(freeze source_call_state))(wmem source_call_world)frame /\frame 2.
Proof.
 destruct(proj1(source_call_initial_model pred nl rho))as[frame[Sub Heap]].
 exists frame; split; [exact Sub|]; split.
 - apply tagged_call_free_storage_analyzed; [repeat constructor|exact source_writing_tree_call_free|exact Heap].
 - cbn in Heap; destruct Heap as[p1[rest[D[J[R1[p2[empty[D2[J2[R2 E]]]]]]]]]].
   apply J; right; apply J2; left; apply(proj2(proj2 R2)); reflexivity.
Qed.
