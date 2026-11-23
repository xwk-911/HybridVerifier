From Coq Require Import List Arith Bool Sorting.Permutation.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume MemoryFrame
 DeclarationCPS ScopeExitCPS TaggedHeapPartition TaggedHeapRefinement IndexedSymbolicUnfold.
From HybridQCP Require Import BorrowedAccessWrite.
Import ListNotations.
Set Implicit Arguments.
Definition declare_access_tag tags address T :=(true,Storage(Cell address T None))::tags.
Theorem borrowed_declaration_access pred rho w tags owned borrowed x T address a after :
 predicates_local pred ->tagged_access_model pred rho w tags owned borrowed ->
 concrete_declare w x T a after ->denote rho address=a ->
 tagged_access_model pred rho after(declare_access_tag tags address T)(union_perm(fun z=>z=a)owned)borrowed.
Proof.
 intros Local[Owned[Borrowed[Apart Sub]]]Declare Address; inversion Declare; subst after.
 destruct H as[Nonzero[Empty Fresh]].
 assert(subperm owned(wperm w))as OwnSub by(intros z Own; apply Sub; left; exact Own).
 assert(subperm borrowed(wperm w))as BorrowSub by(intros z Own; apply Sub; right; exact Own).
 assert(heap_meaning pred rho(partition_side true tags)(allocated_memory(wmem w)a T)owned)as OwnedAfter.
 { eapply heap_local; [exact Local|apply allocated_memory_preserves; eassumption|exact Owned]. }
 assert(heap_meaning pred rho(partition_side false tags)(allocated_memory(wmem w)a T)borrowed)as BorrowAfter.
 { eapply heap_local; [exact Local|apply allocated_memory_preserves; eassumption|exact Borrowed]. }
 unfold tagged_access_model,declare_access_tag; rewrite !partition_side_cons; cbn [Bool.eqb]. split.
 - exists(fun z=>z=a),owned; split.
   + intros z -> Own; apply Fresh,OwnSub,Own.
   + split; [intro z; reflexivity|]. split; [|exact OwnedAfter].
     cbn; rewrite Address; split; [exact Nonzero|]. split.
     * exists None; unfold allocated_memory; destruct(Nat.eq_dec a a); congruence.
     * intro z; reflexivity.
 - split; [exact BorrowAfter|]. split.
   + intros z[->|Own]Borrow; [apply Fresh,BorrowSub,Borrow|exact(Apart z Own Borrow)].
   + intros z[[->|Own]|Borrow]; [right; reflexivity|left; apply OwnSub,Own|left; apply BorrowSub,Borrow].
Qed.
Theorem borrowed_release_selected_access pred rho w tags owned borrowed index address T content saved after :
 predicates_local pred ->tagged_access_model pred rho w tags owned borrowed ->
 nth_error tags index=Some(true,Storage(Cell address T content)) ->
 concrete_leave w(denote rho address)T saved after ->
 exists remaining,tagged_access_model pred rho after(remove_tagged_index index tags)remaining borrowed /\
 (forall a,remaining a <->owned a /\a<>denote rho address).
Proof.
 intros Local[Owned[Borrowed[Apart Sub]]]Selected Leave.
 pose proof(@selected_other_side index true(Storage(Cell address T content))tags Selected)as Other; cbn [negb]in Other.
 apply nth_error_split in Selected as[pre[post[Shape Length]]]; subst tags index.
 rewrite remove_tagged_prefix in Other|-*.
 assert(heap_meaning pred rho(Storage(Cell address T content)::(partition_side true pre++partition_side true post))(wmem w)owned)as Reordered.
 { eapply heap_permutation; [apply Permutation_sym,Permutation_middle|].
   rewrite partition_side_app,partition_side_cons in Owned; exact Owned. }
 destruct Reordered as[cell[remaining[Separate[Join[Cell Rest]]]]].
 assert(forall a,cell a <->a=denote rho address)as CellOwn.
 { destruct content; exact(proj2(proj2 Cell)). }
 assert(forall a,remaining a <->owned a /\a<>denote rho address)as Remaining.
 { intro a; split.
   - intro Own; split; [apply Join; right; exact Own|]. intro Eq; apply(Separate a); [apply CellOwn,Eq|exact Own].
   - intros[Own Away]; apply Join in Own; destruct Own as[Hit|RestOwn]; [apply CellOwn in Hit; contradiction|exact RestOwn]. }
 assert(memory_agrees(union_perm remaining borrowed)(wmem w)(wmem after))as Mem.
 { inversion Leave; subst. intros a[Own|Borrow]; cbn; unfold released_memory; destruct(Nat.eq_dec a(denote rho address)); [|reflexivity| |reflexivity].
   - exact(False_rect _ (proj2(proj1(Remaining a)Own)e)).
   - exfalso; apply(Apart a); [apply Join; left; apply CellOwn,e|exact Borrow]. }
 exists remaining; split; [|exact Remaining]. split.
 - rewrite partition_side_app. eapply heap_local; [exact Local|intros a Own; apply Mem; left; exact Own|exact Rest].
 - split.
   + rewrite Other; eapply heap_local; [exact Local|intros a Own; apply Mem; right; exact Own|exact Borrowed].
   + split.
     * intros a Own; apply Apart; exact(proj1(proj1(Remaining a)Own)).
     * inversion Leave; subst; intros a[Own|Borrow]; split.
       -- apply Sub; left; exact(proj1(proj1(Remaining a)Own)).
       -- exact(proj2(proj1(Remaining a)Own)).
       -- apply Sub; right; exact Borrow.
       -- intro Eq; apply(Apart a); [apply Join; left; apply CellOwn,Eq|exact Borrow].
Qed.
