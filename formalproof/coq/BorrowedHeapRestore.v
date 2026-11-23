From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume WriteBounds
 TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds.
Import ListNotations.
Set Implicit Arguments.
(* The access model certifies the retained resources even when an incomplete
   matcher has forgotten them from the ordinary symbolic heap. *)
Definition restore_access_heap (tags:tagged_resources) s :=with_heaps s(map snd tags)(hopt(freeze s)).
Lemma restore_access_heap_shape tags s :h(freeze(restore_access_heap tags s))=map snd tags.
Proof. reflexivity. Qed.
Lemma restore_access_heap_models pred nl rho w tags s owned borrowed :
 models pred nl rho s w ->tagged_access_model pred rho w tags owned borrowed ->
 models pred nl rho(restore_access_heap tags s)w.
Proof.
 intros[Old Rest]Access; split; [|exact Rest].
 exists(union_perm owned borrowed); split; [exact(proj2(proj2(proj2 Access)))|].
 apply tagged_access_full_heap,Access.
Qed.
Lemma restore_access_heap_wf tags s :heap_wf(freeze s) ->heap_wf(freeze(restore_access_heap tags s)).
Proof. exact(fun H=>H). Qed.
Lemma restore_access_heap_bounded n tags s :bounded_state n s ->below n(access_vars tags) ->
 bounded_state n(restore_access_heap tags s).
Proof. intros Bound Tags; apply with_heaps_bounded; [exact Bound|exact Tags|apply bound_hopt,Bound]. Qed.
Lemma restore_access_heap_logs tags s :vcs(restore_access_heap tags s)=vcs s.
Proof. reflexivity. Qed.
