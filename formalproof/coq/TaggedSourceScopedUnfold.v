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
From HybridQCP Require Import TaggedSourceRefinedScope.
Lemma tagged_scoped_heap_permission_equivalent selected pred nl specs rho env body hs m p q :
 (forall a,p a<->q a) ->tagged_tree_scoped_heap selected pred nl specs rho env body hs m p ->
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m q.
Proof.
 intros Equal Heap; destruct hs as[|r hs].
 - intros a Own; apply(Heap a),Equal,Own.
 - destruct Heap as[pr[pt[D[J[Head Tail]]]]]; exists pr,pt; split; [exact D|]; split; [|auto].
   intro a; rewrite <-Equal; apply J.
Qed.
Theorem tagged_scoped_heap_append_join left right :forall selected pred nl specs rho env body m p q total,
 tagged_tree_scoped_heap selected pred nl specs rho env body left m p ->
 tagged_tree_scoped_heap selected pred nl specs rho env body right m q ->
 disjoint p q ->joins p q total ->
 tagged_tree_scoped_heap selected pred nl specs rho env body(left++right)m total.
Proof.
 induction left as[|r left IH]; intros selected pred nl specs rho env body m p q total Left Right Apart Join.
 - eapply tagged_scoped_heap_permission_equivalent; [|exact Right].
   intro a; rewrite(Join a); split; [auto|intros[False|Own]; [exfalso; exact(Left a False)|exact Own]].
 - destruct Left as[pr[pt[D[J[Head Tail]]]]].
   exists pr,(union_perm pt q); split.
   + intros a Own[Rest|Other]; [exact(D a Own Rest)|apply(Apart a); [apply J; auto|exact Other]].
   + split.
     * intro a; rewrite(Join a),(J a); unfold union_perm; tauto.
     * split; [exact Head|]. eapply IH; [exact Tail|exact Right| |intro a; reflexivity].
       intros a Rest Other; apply(Apart a); [apply J; auto|exact Other].
Qed.
Theorem tagged_scoped_private_head_expansion selected pred nl specs rho env body id args rest expanded m total :
 tagged_tree_scoped_heap selected pred nl specs rho env body(Predicate id args::rest)m total ->
 (forall p,resource_meaning pred rho(Predicate id args)m p ->heap_meaning pred rho expanded m p) ->
 tagged_tree_scoped_heap selected pred nl specs rho env body(expanded++rest)m total.
Proof.
 intros[pr[pt[D[J[Head Tail]]]]]Expansion.
 eapply tagged_scoped_heap_append_join; [|exact Tail|exact D|exact J].
 eapply tagged_private_predicate_expansion_scope; [exact Head|apply Expansion; exact(proj1 Head)].
Qed.
From HybridQCP Require Import IndexedSymbolicUnfold TaggedHeapPartition.
Theorem tagged_scoped_selected_frame hs :forall selected pred nl specs rho env body index r m total,
 nth_error hs index=Some r ->tagged_tree_scoped_heap selected pred nl specs rho env body hs m total ->
 exists pc rest,
 (resource_meaning pred rho r m pc /\tagged_tree_footprint_protected pred nl specs rho env body pc /\
 resource_write_scope selected env(tagged_tree_write_hints body)r pc) /\
 tagged_tree_scoped_heap selected pred nl specs rho env body(remove_unfold_index index hs)m rest /\
 disjoint pc rest /\joins pc rest total.
Proof.
 induction hs as[|head hs IH]; intros selected pred nl specs rho env body index r m total At Heap; [destruct index; discriminate|].
 destruct Heap as[ph[pt[D[J[Head Tail]]]]]; destruct index as[|index].
 - inversion At; subst r; exists ph,pt; auto.
 - destruct(IH selected pred nl specs rho env body index r m pt At Tail)as[pc[rest[Block[Remaining[Apart Join]]]]].
   exists pc,(union_perm ph rest); split; [exact Block|]; split.
   + exists ph,rest; split.
     * intros a H R; apply(D a H),Join; auto.
     * split; [intro a; reflexivity|auto].
   + split.
     * intros a Own[H|R]; [apply(D a H),Join; auto|exact(Apart a Own R)].
     * intro a; rewrite(J a),(Join a); unfold union_perm; tauto.
Qed.
Theorem tagged_scoped_selected_partition selected pred nl specs rho env body xs index side id args m total :
 nth_error xs index=Some(side,Predicate id args) ->
 tagged_tree_scoped_heap selected pred nl specs rho env body(partition_side side xs)m total ->
 exists pc rest,
 (resource_meaning pred rho(Predicate id args)m pc /\tagged_tree_footprint_protected pred nl specs rho env body pc /\
 resource_write_scope selected env(tagged_tree_write_hints body)(Predicate id args)pc) /\
 tagged_tree_scoped_heap selected pred nl specs rho env body(partition_side side(remove_tagged_index index xs))m rest /\
 disjoint pc rest /\joins pc rest total.
Proof.
 intros At Heap; destruct(@selected_same_side index side id args xs At)as[position[Selected Removed]].
 destruct(@tagged_scoped_selected_frame(partition_side side xs)selected pred nl specs rho env body position(Predicate id args)m total Selected Heap)
 as[pc[rest[Block[Frame[Apart Join]]]]]. exists pc,rest; rewrite <-Removed; auto.
Qed.
Theorem tagged_scoped_private_replacement selected pred nl specs rho env body xs index id args delta m pc rest total :
 (resource_meaning pred rho(Predicate id args)m pc /\tagged_tree_footprint_protected pred nl specs rho env body pc /\
 resource_write_scope selected env(tagged_tree_write_hints body)(Predicate id args)pc) ->
 tagged_tree_scoped_heap selected pred nl specs rho env body(partition_side false(remove_tagged_index index xs))m rest ->
 heap_meaning pred rho delta m pc ->disjoint pc rest ->joins pc rest total ->
 tagged_tree_scoped_heap selected pred nl specs rho env body(partition_side false(replace_tagged_resource index false delta xs))m total.
Proof.
 intros Block Frame Expansion Apart Join; rewrite replacement_same_side.
 eapply tagged_scoped_heap_append_join; [|exact Frame|exact Apart|exact Join].
 eapply tagged_private_predicate_expansion_scope; eassumption.
Qed.
Lemma tagged_scoped_heap_erases hs :forall selected pred nl specs rho env body m p,
 tagged_tree_scoped_heap selected pred nl specs rho env body hs m p ->heap_meaning pred rho hs m p.
Proof.
 induction hs as[|r hs IH]; intros selected pred nl specs rho env body m p Heap; [exact Heap|].
 destruct Heap as[pr[pt[D[J[[R Scope]Rest]]]]]; exists pr,pt; split; [exact D|]; split; [exact J|]; split; [exact R|].
 eapply IH; exact Rest.
Qed.
