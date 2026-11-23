From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume QuantifiedSupport ProductionBinders
 MemoryFrame WriteBounds ParameterInitialization ParameterVerify ParameterInitializationSlots ParameterCleanupEntry ParameterCleanupCPS
 TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedHeapRestore.
Import ListNotations.
Set Implicit Arguments.

(* All actual retained caller resources are read-only in the callee. Newly
   allocated parameter cells alone start as owned. Require production may add
   its independently justified logical resources after this entry setup. *)
Definition borrowed_parameter_tags bs n private_heap :tagged_resources :=
 map(fun r=>(true,r))(h(freeze(parameter_entry bs n)))++map(fun r=>(false,r))private_heap.
Definition borrowed_parameter_entry bs n private_heap :=
 restore_access_heap(borrowed_parameter_tags bs n private_heap)(parameter_entry bs n).
Lemma borrowed_parameter_entry_shape bs n private_heap :
 map snd(borrowed_parameter_tags bs n private_heap)=h(freeze(borrowed_parameter_entry bs n private_heap)).
Proof. reflexivity. Qed.
Lemma borrowed_parameter_tags_bounded bs n private_heap :
 bounded_state(n+length bs)(parameter_entry bs n) ->below n(flat_map resource_vars private_heap) ->
 below(n+length bs)(access_vars(borrowed_parameter_tags bs n private_heap)).
Proof.
 intros Params Private; unfold access_vars,borrowed_parameter_tags; rewrite map_app,!map_map; cbn; rewrite !map_id,flat_map_app.
 apply below_app; split; [apply bound_h,Params|exact(@below_mono n(n+length bs)_ ltac:(lia)Private)].
Qed.

Theorem borrowed_parameter_entry_setup pred nl rho before bs n entry addresses private_heap private :
 predicates_local pred ->below n(parameter_vars bs) ->below n(flat_map resource_vars private_heap) ->
 parameters_run rho before bs entry addresses ->
 heap_meaning pred rho private_heap(wmem before)private ->subperm private(wperm before) ->
 exists rho' parameters,agrees_below n rho rho' /\
 models pred nl rho'(borrowed_parameter_entry bs n private_heap)entry /\
 heap_wf(freeze(borrowed_parameter_entry bs n private_heap)) /\
 bounded_state(n+length bs)(borrowed_parameter_entry bs n private_heap) /\
 tagged_access_model pred rho' entry(borrowed_parameter_tags bs n private_heap)parameters private /\
 below(n+length bs)(access_vars(borrowed_parameter_tags bs n private_heap)) /\
 disjoint(wperm before)parameters /\
 cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
 intros Local Vars PrivateVars Actual PrivateHeap PrivateSub.
 destruct(@parameter_entry_with_slots_setup pred nl rho before bs n entry addresses(wperm before)
 Local Vars Actual ltac:(intros a H; exact H))
 as(rho' & parameters & Agree & Model & Wf & Bound & Heap & Sub & Separate & Slots).
 assert(heap_meaning pred rho private_heap(wmem entry)private)as PrivateAfter.
 { eapply heap_local; [exact Local| |exact PrivateHeap].
   intros a H; apply(parameters_memory Actual),PrivateSub,H. }
 assert(heap_meaning pred rho' private_heap(wmem entry)private)as Borrowed.
 { apply(@heap_agree pred rho rho' private_heap(bounded_agreement PrivateVars Agree)); exact PrivateAfter. }
 assert(subperm private(wperm entry))as BorrowedSub.
 { intros a H; apply(parameters_permissions Actual a); left; apply PrivateSub,H. }
 assert(tagged_access_model pred rho' entry(borrowed_parameter_tags bs n private_heap)parameters private)as Access.
 { unfold tagged_access_model,borrowed_parameter_tags; rewrite !partition_side_app,!partition_side_repeated; cbn; rewrite app_nil_r.
   split; [exact Heap|]. split; [exact Borrowed|]. split.
   - intros a Own Read; apply(Separate a); [apply PrivateSub,Read|exact Own].
   - intros a[Own|Read]; [apply Sub,Own|apply BorrowedSub,Read]. }
 pose proof(@borrowed_parameter_tags_bounded bs n private_heap Bound PrivateVars)as TagsBound.
 exists rho',parameters; split; [exact Agree|]. split.
 - apply restore_access_heap_models with(owned:=parameters)(borrowed:=private); assumption.
 - split; [apply restore_access_heap_wf,Wf|]. split; [apply restore_access_heap_bounded; assumption|].
   split; [exact Access|]. split; [exact TagsBound|]. split; [exact Separate|exact Slots].
Qed.

Lemma borrowed_parameter_logical_separation pred nl rho before bs n entry addresses private_heap private logical :
 predicates_local pred ->below n(parameter_vars bs) ->below n(flat_map resource_vars private_heap) ->
 parameters_run rho before bs entry addresses ->heap_meaning pred rho private_heap(wmem before)private ->subperm private(wperm before) ->
 subperm logical(wperm before) ->disjoint logical private ->
 exists rho' parameters,agrees_below n rho rho' /\
 models pred nl rho'(borrowed_parameter_entry bs n private_heap)entry /\
 heap_wf(freeze(borrowed_parameter_entry bs n private_heap)) /\
 bounded_state(n+length bs)(borrowed_parameter_entry bs n private_heap) /\
 tagged_access_model pred rho' entry(borrowed_parameter_tags bs n private_heap)parameters private /\
 disjoint logical(union_perm parameters private) /\subperm logical(wperm entry) /\
 cleanup_slot_values rho'(symbolic_parameter_slots bs n)=initialized_parameter_slots bs addresses.
Proof.
 intros Local Vars PrivateVars Actual Heap PrivateSub LogicalSub Apart.
 destruct(@borrowed_parameter_entry_setup pred nl rho before bs n entry addresses private_heap private
 Local Vars PrivateVars Actual Heap PrivateSub)
 as(rho' & parameters & Agree & Model & Wf & Bound & Access & TagsBound & Fresh & Slots).
 exists rho',parameters; split; [exact Agree|]. split; [exact Model|]. split; [exact Wf|]. split; [exact Bound|].
 split; [exact Access|]. split.
 - intros a Logical[Param|Borrowed]; [apply(Fresh a); [apply LogicalSub,Logical|exact Param]|apply(Apart a Logical Borrowed)].
 - split; [intros a H; apply(parameters_permissions Actual a); left; apply LogicalSub,H|exact Slots].
Qed.
