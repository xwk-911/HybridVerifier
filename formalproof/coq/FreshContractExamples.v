From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ObjectAllocation AllocationFacts FreshContract FiniteMixedCalls.
Import ListNotations.
Set Implicit Arguments.
Definition fresh_empty_world :=World(fun _=>None)(fun _=>False)(fun _=>None).
Lemma allocate_empty_at_two :concrete_allocate fresh_empty_world[0]2(object_world fresh_empty_world 2[0]).
Proof. constructor; [discriminate|]. split; [lia|intros a H; split; cbn; auto]. Qed.
Example nullable_failure_satisfies_effect :allocator_effect(Some[0])fresh_empty_world 0 fresh_empty_world.
Proof. left; reflexivity. Qed.
Example nullable_failure_does_not_supply_fresh :~fresh_contract fresh_empty_world fresh_empty_world 0 1.
Proof. intros[Pos[[N Rest] More]]; contradiction. Qed.
Example pointer_value_may_equal_new_result :
 fresh_contract pointer_value_world(object_world pointer_value_world 2[0])2 1.
Proof.
 apply(@concrete_allocate_has_fresh_contract pointer_value_world[0]2(object_world pointer_value_world 2[0])).
 exact(proj1(proj2 stored_pointer_value_is_not_a_live_region)).
Qed.
Example actual_live_old_object_prevents_alias after :
 ~fresh_contract(object_world fresh_empty_world 2[0])after 2 1.
Proof.
 apply live_old_base_cannot_be_fresh; exists(0,None); cbn.
 change(object_memory(wmem fresh_empty_world)2[0](2+0)=Some(0,None)); apply object_memory_slot; reflexivity.
Qed.
(* Removing an old object destroys the premise needed to rebase freshness.
   A local new allocation at 2 can then be the entry-time OLD object address. *)
Example rebase_without_monotone_prefix_is_false :
 fresh_contract fresh_empty_world(object_world fresh_empty_world 2[0])2 1 /\
 ~fresh_contract(object_world fresh_empty_world 2[0])(object_world fresh_empty_world 2[0])2 1.
Proof. split; [exact(concrete_allocate_has_fresh_contract allocate_empty_at_two)|apply actual_live_old_object_prevents_alias]. Qed.
Example old_and_optimistic_regions_need_no_mutual_separation rho before after s :
 symbolic_models(fun _ _=>emp)rho s before ->
 fresh_contract before after 2 1 ->
 Forall(fun P=>prop_meaning P rho)(allocation_facts(Lit 2)1(storage_regions(h s++hopt s))).
Proof.
 intros Model Fresh; eapply fresh_contract_facts; [exact Fresh|].
 eapply heap_regions_certified; exact Model.
Qed.
