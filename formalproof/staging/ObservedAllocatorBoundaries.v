From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS ObjectAllocation AllocationFacts
 SupportedObservedSourceCall SupportedObservedFreshCall.
From HybridQCPWork Require Import CertifiedAllocationRegions AllocatorObservedSourceCall CheckedRegionalObservedAllocatorCall.
Import ListNotations.
Set Implicit Arguments.
Theorem observed_nonallocator_source_unchanged demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start regions log Q :
 exec_allocator_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start None regions log Q=
 exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q.
Proof. reflexivity. Qed.
Theorem stored_pointer_known_region_not_certified rho :
 ~region_certified rho pointer_value_world(AllocationRegion(Lit 2)(Some 1)).
Proof.
 intros[Null|[Positive Live]]; [discriminate|].
 destruct(Live 2 ltac:(unfold slot_region; cbn; lia))as[cell Bad]; cbn in Bad; discriminate.
Qed.
Theorem stored_pointer_unknown_region_not_certified rho :
 ~region_certified rho pointer_value_world(AllocationRegion(Lit 2)None).
Proof. intros[Null|[cell Bad]]; [discriminate|cbn in Bad; discriminate]. Qed.
Theorem null_allocation_region_certified rho w width :region_certified rho w(AllocationRegion(Lit 0)width).
Proof. left; reflexivity. Qed.
Theorem allocator_without_extra_regions allocation s result :
 regional_allocation_facts allocation s[]result=FiniteMixedCalls.call_allocation_facts allocation s result.
Proof. destruct allocation; cbn[regional_allocation_facts FiniteMixedCalls.call_allocation_facts]; [rewrite app_nil_r|]; reflexivity. Qed.
