From Coq Require Import List Arith Bool Sorting.Permutation.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS PredicateConsume MemoryFrame WriteCPS
 TaggedHeapPartition TaggedHeapRefinement IndexedSymbolicUnfold BorrowedAccessWrite.
Import ListNotations.
Set Implicit Arguments.
Theorem selected_owned_storage_frame pred rho tags m owned index address T content :
 heap_meaning pred rho(partition_side true tags)m owned ->nth_error tags index=Some(true,Storage(Cell address T content)) ->
 exists cell remaining,resource_meaning pred rho(Storage(Cell address T content))m cell /\
 heap_meaning pred rho(partition_side true(remove_tagged_index index tags))m remaining /\
 disjoint cell remaining /\joins cell remaining owned /\(forall a,cell a <->a=denote rho address).
Proof.
 intros Owned Selected; apply nth_error_split in Selected as[pre[post[Shape Length]]]; subst tags index.
 rewrite remove_tagged_prefix,partition_side_app.
 assert(heap_meaning pred rho(Storage(Cell address T content)::(partition_side true pre++partition_side true post))m owned)as Reordered.
 { eapply heap_permutation; [apply Permutation_sym,Permutation_middle|].
   rewrite partition_side_app,partition_side_cons in Owned; exact Owned. }
 destruct Reordered as[cell[remaining[Separate[Join[Cell Rest]]]]].
 exists cell,remaining; split; [exact Cell|]. split; [exact Rest|]. split; [exact Separate|]. split; [exact Join|].
 destruct content; exact(proj2(proj2 Cell)).
Qed.
Definition written_access_tags index tags address T value :=
 (true,Storage(Cell address T(Some value)))::remove_tagged_index index tags.
Theorem borrowed_write_selected_access pred rho w tags owned borrowed index old_address address T content value after :
 predicates_local pred ->tagged_access_model pred rho w tags owned borrowed ->
 nth_error tags index=Some(true,Storage(Cell old_address T content)) ->denote rho address=denote rho old_address ->
 concrete_write w(denote rho address)T(denote rho value)after ->
 tagged_access_model pred rho after(written_access_tags index tags address T value)owned borrowed.
Proof.
 intros Local[Owned[Borrowed[Apart Sub]]]Selected Eq Write.
 destruct(@selected_owned_storage_frame pred rho tags(wmem w)owned index old_address T content Owned Selected)
 as(cell & remaining & CellMeaning & Rest & Separate & Join & CellOwn).
 assert(owned(denote rho address))as Own by(apply Join; left; apply CellOwn,Eq).
 assert(memory_agrees(union_perm remaining borrowed)(wmem w)(wmem after))as Mem.
 { inversion Write; subst after; apply write_away; intros z[RestOwn|Borrow]Equal.
   - apply(Separate z); [apply CellOwn; rewrite Equal; exact Eq|exact RestOwn].
   - subst z; exact(Apart _ Own Borrow). }
 unfold tagged_access_model,written_access_tags; rewrite !partition_side_cons; cbn [Bool.eqb]. split.
 - exists cell,remaining; split; [exact Separate|]. split; [exact Join|]. split.
   + inversion Write; subst after. split; [assumption|]. split.
     * cbn; unfold write; destruct(Nat.eq_dec(denote rho address)(denote rho address)); congruence.
     * intro z; rewrite CellOwn; cbn; rewrite Eq; reflexivity.
   + eapply heap_local; [exact Local|intros a InRest; apply Mem; left; exact InRest|exact Rest].
 - split.
   + pose proof(@selected_other_side index true(Storage(Cell old_address T content))tags Selected)as Other; cbn [negb]in Other; rewrite Other.
     eapply heap_local; [exact Local|intros a InBorrow; apply Mem; right; exact InBorrow|exact Borrowed].
   + split; [exact Apart|]. inversion Write; subst; exact Sub.
Qed.
