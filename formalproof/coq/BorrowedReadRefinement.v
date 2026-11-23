From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume MemoryFrame
 RefiningHeapOrigin InitializedLoadCoverage TracedHeapOrigin ReadAddressExposure ExpressionReadFootprint GuardedResourceViews
 TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition.
From HybridQCP Require Import BorrowedAccessWrite.
Import ListNotations.
Set Implicit Arguments.
Theorem borrowed_read_refinement_preserves_access pred rho w tags out reads owned borrowed observed :
 tagged_access_model pred rho w tags owned borrowed ->
 traced_heap_origin rho(map snd tags)out reads ->initialized_heap(refinement_delta(map snd tags)out) ->
 trace_addresses_exposed rho(map snd tags)(union_perm owned borrowed)reads ->trace_addresses_visible rho out reads ->
 Forall(wperm w)reads ->heap_meaning pred rho out(wmem w)observed ->
 map snd(read_result_tags tags out)=out /\
 tagged_access_model pred rho w(read_result_tags tags out)
 (read_logical_permission owned(union_perm owned borrowed)reads)borrowed.
Proof.
 intros[Owned[Borrowed[Apart Sub]]]Origin Init Exposure Visible ReadPerm Heap.
 destruct(@tagged_read_partition pred rho tags out reads(wmem w)owned borrowed(union_perm owned borrowed)observed
 Origin Init Exposure Visible Owned Borrowed Apart ltac:(intro a; reflexivity)Heap)
 as[Shape[NewOwned[SameBorrowed[Separate Join]]]].
 split; [exact Shape|]. split; [exact NewOwned|]. split; [exact SameBorrowed|]. split; [exact Separate|].
 intros a Own; apply Join in Own; destruct Own as[Old|Read]; [apply Sub,Old|].
 apply Forall_forall with(x:=a)in ReadPerm; assumption.
Qed.
