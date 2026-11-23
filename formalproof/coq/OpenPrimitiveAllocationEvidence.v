From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall CallPrefixSafety FiniteMixedCalls SourceFunctionDispatch
 OpenProcedureSignatures OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness.
Import ListNotations.
Set Implicit Arguments.
(* Allocation classification is independent of this trust selector: an internal
   classified allocator remains classified and uses the checked fact VC. *)
Definition foreign_allocator_enabled(functions:nat->option source_function_code)(flags:nat->bool)fn :=
 match functions fn with Some _=>false|None=>flags fn end.
Lemma internal_allocator_uses_certificate functions flags fn f :functions fn=Some f ->
 foreign_allocator_enabled functions flags fn=false.
Proof. intro Found; unfold foreign_allocator_enabled; rewrite Found; reflexivity. Qed.
Theorem open_returns_primitive_allocation_evidence rho functions externals E flags allocation :
 (forall fn args before value after,functions fn=None ->external_declared externals fn ->flags fn=true ->
 machine_returns E fn args before value after ->allocator_effect(allocation fn)before value after) ->
 forall fn args before value after,foreign_allocator_enabled functions flags fn=true ->
 open_recursive_returns rho functions(external_declared externals)E fn args before value after ->
 allocator_effect(allocation fn)before value after.
Proof.
 intros External fn args before value after Enabled Actual; destruct Actual.
 - unfold foreign_allocator_enabled in Enabled; rewrite H in Enabled; discriminate.
 - eapply External; [exact H|exact H0| |exact H1].
   unfold foreign_allocator_enabled in Enabled; rewrite H in Enabled; exact Enabled.
Qed.
Theorem open_machine_primitive_allocation_evidence rho functions externals E flags allocation :
 (forall fn args before value after,functions fn=None ->external_declared externals fn ->flags fn=true ->
 machine_returns E fn args before value after ->allocator_effect(allocation fn)before value after) ->
 forall fn args before value after,foreign_allocator_enabled functions flags fn=true ->
 machine_returns(open_recursive_machine rho functions(external_declared externals)E)fn args before value after ->
 allocator_effect(allocation fn)before value after.
Proof.
 intros External fn args before value after Enabled Actual.
 eapply open_returns_primitive_allocation_evidence; [exact External|exact Enabled|].
 eapply open_recursive_machine_returns_sound; exact Actual.
Qed.
