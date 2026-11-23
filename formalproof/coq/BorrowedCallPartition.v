From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ResourceFilter MemoryFrame
 TaggedHeapPartition BorrowedAccessWrite HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
Definition retained_call_tags (select:resource->bool)(tags:tagged_resources) :=filter(fun r=>select(snd r))tags.
Definition retains_borrowed (select:resource->bool)(tags:tagged_resources) :=forallb(fun r=>fst r ||select(snd r))tags.
Lemma retained_call_erasure select tags :map snd(retained_call_tags select tags)=filter select(map snd tags).
Proof.
 unfold retained_call_tags; induction tags as[|[tag r]rest IH]; [reflexivity|]; cbn; destruct(select r); cbn; try congruence.
Qed.
Lemma retained_call_partition select side tags :
 partition_side side(retained_call_tags select tags)=filter select(partition_side side tags).
Proof.
 unfold retained_call_tags,partition_side; induction tags as[|[tag r]rest IH]; [reflexivity|].
 cbn; destruct(select r)eqn:E; destruct(Bool.eqb tag side)eqn:F; cbn; rewrite ?E,?F; cbn; congruence.
Qed.
Lemma retained_call_borrowed select tags :retains_borrowed select tags=true ->
 partition_side false(retained_call_tags select tags)=partition_side false tags.
Proof.
 induction tags as[|[tag r]rest IH]; [reflexivity|].
 cbn[retains_borrowed forallb fst snd]; rewrite andb_true_iff; intros[Head Tail].
 unfold retained_call_tags at 1; cbn[filter snd]; rewrite partition_side_cons.
 destruct tag; cbn in Head|-*.
 - destruct(select r); [rewrite partition_side_cons|]; cbn; apply IH,Tail.
 - rewrite Head,partition_side_cons; cbn; f_equal; apply IH,Tail.
Qed.
Theorem retained_call_access pred rho w select tags owned borrowed :
 tagged_access_model pred rho w tags owned borrowed ->retains_borrowed select tags=true ->
 exists remaining,subperm remaining owned /\tagged_access_model pred rho w(retained_call_tags select tags)remaining borrowed.
Proof.
 intros[Owned[Borrowed[Apart Sub]]]Kept.
 destruct(@filter_heap_subperm pred rho select(partition_side true tags)(wmem w)owned Owned)as[remaining[Included Heap]].
 exists remaining; split; [exact Included|]. split; [rewrite retained_call_partition; exact Heap|].
 split; [rewrite retained_call_borrowed; assumption|]. split.
 - intros a Own; apply Apart,Included,Own.
 - intros a[Own|Borrow]; apply Sub; [left; apply Included,Own|right; exact Borrow].
Qed.
Theorem retained_access_after_call pred rho before after tags owned borrowed :
 predicates_local pred ->tagged_access_model pred rho before tags owned borrowed ->
 protected_call_effect before(union_perm owned borrowed)after ->
 tagged_access_model pred rho after tags owned borrowed.
Proof.
 intros Local[Owned[Borrowed[Apart Sub]]]Effect; split.
 - eapply heap_local; [exact Local|intros a Own; apply(protected_memory Effect); left; exact Own|exact Owned].
 - split.
   + eapply heap_local; [exact Local|intros a Own; apply(protected_memory Effect); right; exact Own|exact Borrowed].
   + split; [exact Apart|intros a Own; apply(protected_permission Effect); exact Own].
Qed.

From HybridQCP Require Import ResourceCaseAlgebra.
Definition returned_call_tags delta tags :tagged_resources :=map(fun r=>(true,r))delta++tags.
Lemma returned_call_erasure delta tags :map snd(returned_call_tags delta tags)=delta++map snd tags.
Proof. unfold returned_call_tags; rewrite map_app,map_map; cbn; rewrite map_id; reflexivity. Qed.
Theorem returned_call_access pred rho after delta tags retained borrowed returned :
 tagged_access_model pred rho after tags retained borrowed ->heap_meaning pred rho delta(wmem after)returned ->
 subperm returned(wperm after) ->disjoint returned(union_perm retained borrowed) ->
 tagged_access_model pred rho after(returned_call_tags delta tags)(union_perm returned retained)borrowed.
Proof.
 intros[Owned[Borrowed[Apart Sub]]]Produced ReturnedSub Separate.
 unfold tagged_access_model,returned_call_tags; rewrite !partition_side_app,!partition_side_repeated; cbn.
 split.
 - apply resource_heap_append; exists returned,retained; split.
   + intros a New Old; apply(Separate a New); left; exact Old.
   + split; [intro a; reflexivity|]. split; assumption.
 - split; [exact Borrowed|]. split.
   + intros a[New|Old]Borrow; [apply(Separate a New); right; exact Borrow|exact(Apart a Old Borrow)].
   + intros a[[New|Old]|Borrow]; [apply ReturnedSub,New|apply Sub; left; exact Old|apply Sub; right; exact Borrow].
Qed.
