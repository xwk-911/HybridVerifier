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
Definition source_retained_one_config :tagged_loop_configuration :=fun _ st=>
 TaggedLoopOptions(keep_literal_cell 1)(fun _=>true)
 (select_havoc no_solver st(tagged_tree_write_hints source_writing_tree))(keep_literal_cell 1).
Theorem source_retained_one_certificate pred nl specs rho n loc :
 tagged_syntax_loop_resources pred nl specs no_solver source_retained_one_config rho source_call_state source_call_world n loc source_writing_tree.
Proof.
 apply tagged_syntax_resources_from_protected_frame with(frame:=fun a=>a=1).
 - reflexivity.
 - intros a Own; left; exact Own.
 - apply tagged_call_free_storage_analyzed.
   + repeat constructor.
   + exact source_writing_tree_call_free.
   + change(heap_meaning pred rho[Storage(Cell(Lit 1)0(Some(Lit 7)))](wmem source_call_world)(fun a=>a=1)).
     apply singleton_storage_heap; split; [discriminate|]; split; [reflexivity|intro a; reflexivity].
 - apply keep_literal_cell_protected; reflexivity.
 - intros rho1 Agree a Own; apply tagged_tree_call_free_protection,source_writing_tree_call_free.
 - intros a Own; subst a; unfold may_write; cbn.
   intros[F|[x[[Eq|F]Env]]].
   + destruct F as[Bad|Bad]; [discriminate|contradiction].
   + inversion Eq; subst; discriminate.
   + contradiction.
Qed.
