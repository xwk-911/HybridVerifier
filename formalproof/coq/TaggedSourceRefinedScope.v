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
Lemma select_havoc_refines check s hints old new :
 resource_refines old new ->select_havoc check s hints old=select_havoc check s hints new.
Proof. intro Ref; inversion Ref; subst; reflexivity. Qed.
Lemma resource_write_scope_refines check s hints env old new p :
 resource_refines old new ->
 resource_write_scope(select_havoc check s hints)env hints old p ->
 resource_write_scope(select_havoc check s hints)env hints new p.
Proof. intros Ref Scope; inversion Ref; subst; exact Scope. Qed.
Theorem tagged_scoped_heap_refines pred nl specs rho env body check s old new m p q :
 Forall2 resource_refines old new ->
 tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho env body old m p ->
 heap_meaning pred rho new m q ->
 tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho env body new m p.
Proof.
 intro Ref; revert p q; induction Ref; intros p q Old New; [exact Old|].
 destruct Old as[pr[pt[D[J[[R[Calls Writes]]Rest]]]]].
 destruct New as[qr[qt[Dq[Jq[Rq Restq]]]]].
 exists pr,pt; split; [exact D|]; split; [exact J|]; split.
 - split; [eapply resource_refines_rebuild; eassumption|]; split; [exact Calls|].
   eapply resource_write_scope_refines; eassumption.
 - eapply IHRef; eassumption.
Qed.
Lemma read_result_private_refines tags out :
 extends_refined_heap(map snd tags)out ->
 Forall2 resource_refines(partition_side false tags)(partition_side false(read_result_tags tags out)).
Proof.
 intros Origin; destruct(refined_heap_partition Origin)as[Shape Ref].
 unfold read_result_tags; rewrite partition_side_app,partition_side_repeated; cbn.
 apply refine_tags_side,Ref.
Qed.
Theorem tagged_read_private_scope pred nl specs rho env body check s tags out m p q :
 extends_refined_heap(map snd tags)out ->
 tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho env body(partition_side false tags)m p ->
 heap_meaning pred rho(partition_side false(read_result_tags tags out))m q ->
 tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho env body(partition_side false(read_result_tags tags out))m p.
Proof. intros Origin Scope Heap; eapply tagged_scoped_heap_refines; [apply read_result_private_refines,Origin|exact Scope|exact Heap]. Qed.
From HybridQCP Require Import TaggedSourceResidualProtection.
Theorem tagged_private_predicate_expansion_scope selected pred nl specs rho env body id args expanded m p :
 resource_meaning pred rho(Predicate id args)m p /\
 tagged_tree_footprint_protected pred nl specs rho env body p /\
 resource_write_scope selected env(tagged_tree_write_hints body)(Predicate id args)p ->
 heap_meaning pred rho expanded m p ->
 tagged_tree_scoped_heap selected pred nl specs rho env body expanded m p.
Proof.
 intros[Original[Calls Writes]]Expanded.
 eapply tagged_scoped_heap_from_unwritten_frame; [exact Expanded|intros a Own; exact Own|exact Calls|exact Writes].
Qed.
