From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions
 PredicateConsume Consolidate ResourceCaseAlgebra SourceArgumentCompilation QuantifiedSupport ProductionBinders
 InitializedLoadCoverage RefiningHeapOrigin RefiningDelta ReadAddressExposure ExpressionReadFootprint
 GuardedResourceViews TaggedHeapPartition TaggedHeapRefinement TracedHeapOrigin.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedReadPartition BorrowedAccessWrite BorrowedAccessBounds.
(* A newly observed load is a readonly chunk. The protected ghost footprint
   need not be fully represented by the finite symbolic heap. *)
Definition observed_result_tags tags out :=
 map(fun r=>(false,r))(refinement_delta(map snd tags)out)++
 refine_tags tags(refinement_base(map snd tags)out).
Definition observed_read_permission private total reads :=union_perm(read_added_permission total reads)private.
Definition observed_access_model pred rho w tags owned protected :=
 exists seen,tagged_access_model pred rho w tags owned seen /\disjoint owned protected /\subperm protected(wperm w).
Lemma observed_result_tags_erasure tags out :extends_refined_heap(map snd tags)out ->
 map snd(observed_result_tags tags out)=out.
Proof.
 intro Origin; destruct(refined_heap_partition Origin)as[Shape Ref].
 unfold observed_result_tags; rewrite map_app,map_map; cbn; rewrite map_id,refine_tags_erasure; [symmetry; exact Shape|exact Ref].
Qed.
Theorem observed_read_partition pred rho tags out reads m logical private total observed :
 traced_heap_origin rho(map snd tags)out reads ->initialized_heap(refinement_delta(map snd tags)out) ->
 trace_addresses_exposed rho(map snd tags)total reads ->trace_addresses_visible rho out reads ->
 heap_meaning pred rho(partition_side true tags)m logical ->
 heap_meaning pred rho(partition_side false tags)m private ->disjoint logical private ->joins logical private total ->
 heap_meaning pred rho out m observed ->
 map snd(observed_result_tags tags out)=out /\
 heap_meaning pred rho(partition_side true(observed_result_tags tags out))m logical /\
 heap_meaning pred rho(partition_side false(observed_result_tags tags out))m(observed_read_permission private total reads) /\
 disjoint logical(observed_read_permission private total reads) /\
 joins logical(observed_read_permission private total reads)(trace_footprint total reads) /\
 heap_meaning pred rho(refinement_delta(map snd tags)out)m(read_added_permission total reads).
Proof.
 intros Origin Init Exposure Seen L P D J Heap.
 assert(extends_refined_heap(map snd tags)out)as Extended.
 { destruct Origin as[ds[bs[Shape[Ref Addresses]]]]; exists ds,bs; auto. }
 destruct(@refined_heap_partition_meaning pred rho(map snd tags)out m observed Extended Heap)
 as[pd[pb[Delta[Base[Old[Db Jb]]]]]].
 pose proof(@exposed_delta_disjoint pred rho(map snd tags)out reads m pd pb total Origin Init Exposure Delta Base Db)as Apart.
 destruct(refined_heap_partition Extended)as[Shape Ref].
 destruct(@refine_tags_fixed_partition pred rho tags _ m logical private pb Ref L P Base)as[NewL NewP].
 assert(heap_meaning pred rho out m(union_perm pd total))as Rebuilt.
 { rewrite Shape; apply resource_heap_append; exists pd,total; split; [exact Apart|]; split; [intro x; reflexivity|]; split; [exact Delta|].
   rewrite <-(@refine_tags_erasure tags _ Ref); eapply partition_heap_join; eassumption. }
 assert(forall x,In x reads ->union_perm pd total x)as ReadsOwned.
 { intros x Read; apply Forall_forall with(x:=x)in Seen; [|exact Read].
   destruct Seen as[b[T[c[Member Equal]]]]; rewrite <-Equal.
   exact(@Consolidate.heap_storage_footprint pred rho out(Cell b T c)m(union_perm pd total)Rebuilt Member). }
 assert(forall x,pd x <->read_added_permission total reads x)as Added.
 { intro x; split.
   - intro Own; split; [eapply traced_delta_owned_reads; eassumption|exact(Apart x Own)].
   - intros[Read Outside]; destruct(ReadsOwned x Read); [assumption|contradiction]. }
 split; [apply observed_result_tags_erasure,Extended|].
 unfold observed_result_tags; rewrite !partition_side_app,!partition_side_repeated; cbn; split; [exact NewL|]. split.
 - apply resource_heap_append; exists(read_added_permission total reads),private; split.
   + intros x H A; apply(proj2 H); apply(J x); right; exact A.
   + split; [intro x; reflexivity|]; split; [eapply heap_footprint_equivalent; [exact Added|exact Delta]|exact NewP].
 - split.
   + intros x Own[Read|Private]; [apply(proj2 Read); apply(J x); left; exact Own|exact(D x Own Private)].
   + split.
     * intro x; unfold trace_footprint,observed_read_permission,union_perm; split.
       -- intros[Previous|Read].
          ++ apply(J x)in Previous; tauto.
          ++ destruct(ReadsOwned x Read)as[New|Previous]; [right; left; apply Added,New|apply(J x)in Previous; tauto].
       -- intros[Logical|[[Read Outside]|Private]]; [left; apply(J x); left; exact Logical|right; exact Read|left; apply(J x); right; exact Private].
     * eapply heap_footprint_equivalent; [exact Added|exact Delta].
Qed.
Lemma observed_access_agrees pred rho rho' w tags owned protected n :
 below n(access_vars tags) ->agrees_below n rho rho' ->observed_access_model pred rho w tags owned protected ->
 observed_access_model pred rho' w tags owned protected.
Proof.
 intros Vars Agree[seen[Access[Apart Sub]]]; exists seen; split; [eapply tagged_access_agrees; eassumption|auto].
Qed.
Lemma observed_access_protected pred rho w tags owned protected :
 observed_access_model pred rho w tags owned protected ->disjoint owned protected /\subperm protected(wperm w).
Proof. intros[seen[Access Rest]]; exact Rest. Qed.

From HybridQCP Require Import TaggedRecursiveArguments TaggedSourceConsume AutomaticSourceReadTrace RefiningArguments ReadCaseValueTrace.
Definition observed_argument_tags checked(pair:tagged_path) :=
 let delta:=refinement_delta(h(freeze checked))(h(freeze(refined_context(fst pair))))in
 map(fun r=>(false,r))delta++skipn(length delta)(snd pair).
Lemma observed_argument_tags_shape checked tags path :map snd tags=h(freeze checked) ->
 observed_argument_tags checked(path,read_result_tags tags(h(freeze(refined_context path))))=
 observed_result_tags tags(h(freeze(refined_context path))).
Proof.
 intros Shape; unfold observed_argument_tags; cbn; rewrite <-Shape.
 unfold read_result_tags,observed_result_tags; f_equal.
 rewrite skipn_app,skipn_map,skipn_all,length_map,Nat.sub_diag; reflexivity.
Qed.
Definition observed_path_partition pred rho w logical private total reads checked pair :=
 map snd(observed_argument_tags checked pair)=h(freeze(refined_context(fst pair))) /\
 heap_meaning pred rho(partition_side true(observed_argument_tags checked pair))(wmem w)logical /\
 heap_meaning pred rho(partition_side false(observed_argument_tags checked pair))(wmem w)(observed_read_permission private total reads) /\
 disjoint logical(observed_read_permission private total reads) /\
 joins logical(observed_read_permission private total reads)(trace_footprint total reads) /\
 heap_meaning pred rho(refinement_delta(h(freeze checked))(h(freeze(refined_context(fst pair)))))(wmem w)(read_added_permission total reads).
Lemma observed_path_same_reads pred rho w logical private total a b checked pair :
 same_read_addresses a b ->observed_path_partition pred rho w logical private total a checked pair ->
 observed_path_partition pred rho w logical private total b checked pair.
Proof.
 intros Same[Shape[L[P[D[J Delta]]]]]; split; [exact Shape|]. split; [exact L|].
 assert(forall x,observed_read_permission private total a x <->observed_read_permission private total b x)as Equal.
 { intro x; unfold observed_read_permission,read_added_permission,union_perm; rewrite(Same x); reflexivity. }
 split; [eapply heap_footprint_equivalent; [exact Equal|exact P]|]. split.
 - intros x Own Seen; apply(D x Own),(Equal x),Seen.
 - split.
   + intro x; rewrite <-(Equal x); rewrite <-(@trace_footprint_same_addresses total a b Same x); apply J.
   + eapply heap_footprint_equivalent; [|exact Delta].
     intro x; unfold read_added_permission; rewrite(Same x); reflexivity.
Qed.
