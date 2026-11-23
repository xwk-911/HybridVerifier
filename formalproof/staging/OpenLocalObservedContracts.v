From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedSupport ProductionBinders
 ReadSourceAssertions NLFootprintSupport TemplateCall HybridCallBoundary ObservedSupportedCallFrame
 CallParameterBinding TaggedSourceTree ParameterInitialization ParameterCleanupEntry InitializedReturningEntry FunctionReturnCleanup SourceFunctionDispatch
 RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallPrefixSafety.
From HybridQCP Require Import ScopedObservedPartialContracts ObservedContractValuation.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import LocalObservedRecursiveReturns.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineSoundness.
Theorem open_local_observed_contract_closure pred nl demand ambient functions external_names E pre post :
 (forall fn,functions fn=None ->external_names fn ->
 observed_local_partial_contract pred nl demand ambient(machine_returns E)fn(pre fn)(post fn)) ->
 (forall R:function_semantics,
 (forall fn values before value after,R fn values before value after ->open_recursive_returns ambient functions external_names E fn values before value after) ->
 (forall fn,observed_local_partial_contract pred nl demand ambient R fn(pre fn)(post fn)) ->
 forall fn values before value after f bs entry addresses middle,
 functions fn=Some f ->bind_call_parameters(function_formals f)values=Some bs ->parameters_run ambient before bs entry addresses ->
 tagged_tree_runs R ambient entry(function_body f)middle ->
 return_cleanup_executes ambient middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 observed_local_return_property pred nl demand ambient pre post fn values before value after) ->
 forall fn,observed_local_partial_contract pred nl demand ambient(open_recursive_returns ambient functions external_names E)fn(pre fn)(post fn).
Proof.
 intros External Closed.
 set(R:=fun fn values before value after=>open_recursive_returns ambient functions external_names E fn values before value after /\
 observed_local_return_property pred nl demand ambient pre post fn values before value after).
 assert(forall fn values before value after,open_recursive_returns ambient functions external_names E fn values before value after ->R fn values before value after)as All.
 { apply open_recursive_returns_least.
   -
   intros fn values before value after f bs entry addresses middle Found Bind Params Body Return; split.
     + eapply Open_internal_return; [exact Found|exact Bind|exact Params| |exact Return].
     eapply tagged_tree_runs_call_map; [|exact Body]. intros fn' values' w v after' Run; exact(proj1 Run).
     + eapply(Closed R); [| |exact Found|exact Bind|exact Params|exact Body|exact Return].
       * intros fn' values' w v after' Run; exact(proj1 Run).
       * apply local_observed_contract_returns; intros fn' values' w v after' Run; exact(proj2 Run).
   - intros fn values before value after Unknown Declared Actual; split.
     + eapply Open_external_return; eassumption.
     + intros rho logical private Scope Sub Private Apart Pre.
       exact(External fn Unknown Declared rho values before logical private value after Scope Sub Private Apart Pre Actual). }
 apply local_observed_contract_returns; intros fn values before value after Actual; exact(proj2(All fn values before value after Actual)).
Qed.
Theorem open_local_observed_machine_contract pred nl demand ambient functions external_names E pre post :
 (forall fn,observed_local_partial_contract pred nl demand ambient(open_recursive_returns ambient functions external_names E)fn(pre fn)(post fn)) ->
 forall fn,observed_local_partial_contract pred nl demand ambient(machine_returns(open_recursive_machine ambient functions external_names E))fn(pre fn)(post fn).
Proof.
 intros Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual.
 apply open_recursive_machine_returns_sound in Actual; exact(Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual).
Qed.
