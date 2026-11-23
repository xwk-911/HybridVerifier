From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState TemplateCall CallPrefixSafety
 SourceFunctionDispatch CallParameterBinding ParameterInitialization ParameterInitializationSlots ParameterCleanupEntry ParameterCleanup
 FunctionReturnCleanup TaggedSourceTree FiniteExecution DeclarationCPS.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness.
Import ListNotations.
Set Implicit Arguments.
Theorem open_recursive_returns_finite rho functions external_names E :
 (forall fn args before value after,functions fn=None ->external_names fn ->finite_world before ->
  machine_returns E fn args before value after ->finite_world after) ->
 functions_preserve_finiteness(open_recursive_returns rho functions external_names E).
Proof.
 intro External.
 assert(forall fn args before value after,open_recursive_returns rho functions external_names E fn args before value after ->
 finite_world before ->finite_world after)as All.
 {
 apply(@open_recursive_returns_least rho functions external_names E
  (fun fn args before value after=>finite_world before ->finite_world after)).
 - intros fn args before value after f bs entry addresses middle Found Bound Params Body[Eval Cleanup]Fin.
   eapply parameters_cleanup_finite; [exact Cleanup|].
   eapply tagged_tree_finite; [|exact Body|eapply parameters_finite; eassumption].
   intros fn' args' w v after' F Call; exact(Call F).
 - intros fn args before value after Unknown Declared Returned Fin; eapply External; eassumption. }
 intros fn args before value after Fin Run; exact(All fn args before value after Run Fin).
Qed.
Theorem open_recursive_machine_returns_finite rho functions external_names E :
 (forall fn args before value after,functions fn=None ->external_names fn ->finite_world before ->
  machine_returns E fn args before value after ->finite_world after) ->
 functions_preserve_finiteness(machine_returns(open_recursive_machine rho functions external_names E)).
Proof.
 intros External fn args before value after Fin Run.
 eapply open_recursive_returns_finite; [exact External|exact Fin|].
 eapply open_recursive_machine_returns_sound; exact Run.
Qed.
