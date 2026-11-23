From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume ResourceFilter
 ProgramExec TaggedSourceTree TaggedHeapPartition BorrowedAccessWrite BorrowedCallPartition EffectAnalysis FootprintFrames.
From HybridQCPWork Require Import SupportedObservedEffectAnalysis SupportedObservedTreeAnalysis SupportedObservedTreeFootprints SupportedObservedLoopResources.
Import ListNotations.
Set Implicit Arguments.
(* All resource lists and all actual separating witnesses are accepted for a
   skip body: no empty-frame or predicate-precision hypothesis is present. *)
Lemma supported_skip_heap_scope hs :forall pred nl demand pre selected rho env m p,
 heap_meaning pred rho hs m p ->supported_tree_scoped_heap selected pred nl demand pre rho env(TProgram PSkip)hs m p.
Proof.
 induction hs as[|r hs IH]; intros pred nl demand pre selected rho env m p Heap; [exact Heap|].
 destruct Heap as[pr[ph[D[J[R Rest]]]]]; exists pr,ph; split; [exact D|]. split; [exact J|]. split.
 - split; [exact R|]. split.
   + intros a Own fn es values before consumed kind Site; inversion Site.
   + assert(forall a,pr a ->~may_write[]env a)as Away.
     { intros a Own[Unknown|[x[Write Binding]]]; [inversion Unknown|inversion Write]. }
     destruct r as[c|id args]; cbn[resource_write_scope]; [destruct(selected(Storage c)); [exact I|exact Away]|exact Away].
 - eapply IH; exact Rest.
Qed.
Theorem supported_skip_loop_resource_goal pred nl demand pre tags kb selected select n rho w :
 supported_loop_resource_goal pred nl demand pre(TProgram PSkip)tags kb selected select n rho w.
Proof.
 intros owned seen Access; split.
 - destruct(@filter_heap_subperm pred rho kb(partition_side true tags)(wmem w)owned(proj1 Access))as[retained[Sub Heap]].
   exists retained; split; [exact Sub|eapply supported_skip_heap_scope; exact Heap].
 - intros rhoE next residual remaining Agree Le Bound Shape Model Residual.
   eapply supported_skip_heap_scope.
   assert(forall(A:Type)(xs:list A),filter(fun _=>true)xs=xs)as FilterAll by(intros A xs; induction xs; cbn; congruence).
   rewrite FilterAll; exact(proj1 Residual).
Qed.
