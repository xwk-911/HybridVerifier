From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedSupport ProductionBinders
 ReadSourceAssertions NLFootprintSupport TemplateCall HybridCallBoundary ObservedSupportedCallFrame
 CallParameterBinding TaggedSourceTree ParameterInitialization ParameterCleanupEntry InitializedReturningEntry FunctionReturnCleanup SourceFunctionDispatch
 RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallPrefixSafety.
From HybridQCPWork Require Import ScopedObservedPartialContracts ObservedContractValuation.
Import ListNotations.
Set Implicit Arguments.
Definition observed_local_partial_contract pred nl demand ambient impl fn pre post :=
 observed_scoped_partial_contract pred nl demand(read_formula_vars pre++read_formula_vars post)ambient impl fn pre post.
Definition observed_local_return_property pred nl demand ambient pre post :function_semantics :=fun fn values before value after=>
 forall rho logical private,agree_on(read_formula_vars(pre fn)++read_formula_vars(post fn))ambient rho ->
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before(pre fn)logical ->
 protected_call_effect before private after /\exists returned,
 read_source_meaning pred nl rho(value::values)after(post fn)returned /\subperm returned(wperm after) /\disjoint returned private.
Lemma local_observed_contract_returns pred nl demand ambient impl pre post :
 (forall fn,observed_local_partial_contract pred nl demand ambient impl fn(pre fn)(post fn)) <->
 forall fn values before value after,impl fn values before value after ->observed_local_return_property pred nl demand ambient pre post fn values before value after.
Proof.
 split.
 - intros Contracts fn values before value after Actual rho logical private Scope Sub Private Apart Pre.
   exact(Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual).
 - intros All fn rho values before logical private value after Scope Sub Private Apart Pre Actual.
   exact(All fn values before value after Actual rho logical private Scope Sub Private Apart Pre).
Qed.
Lemma local_observed_contract_context pred nl demand ambient impl pre post vars :
 (forall fn,observed_local_partial_contract pred nl demand ambient impl fn(pre fn)(post fn)) ->
 observed_contract_context pred nl demand impl pre post ambient vars.
Proof.
 intros Contracts fn Variables values before logical private value after Sub Private Apart Pre Actual.
 exact(Contracts fn ambient values before logical private value after ltac:(intros x H; reflexivity)Sub Private Apart Pre Actual).
Qed.
Theorem recursive_local_observed_contract_closure pred nl demand ambient functions pre post :
 (forall R:function_semantics,
 (forall fn values before value after,R fn values before value after ->recursive_function_returns ambient functions fn values before value after) ->
 (forall fn,observed_local_partial_contract pred nl demand ambient R fn(pre fn)(post fn)) ->
 forall fn values before value after f bs entry addresses middle,
 functions fn=Some f ->bind_call_parameters(function_formals f)values=Some bs ->parameters_run ambient before bs entry addresses ->
 tagged_tree_runs R ambient entry(function_body f)middle ->
 return_cleanup_executes ambient middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 observed_local_return_property pred nl demand ambient pre post fn values before value after) ->
 forall fn,observed_local_partial_contract pred nl demand ambient(recursive_function_returns ambient functions)fn(pre fn)(post fn).
Proof.
 intro Closed.
 set(R:=fun fn values before value after=>recursive_function_returns ambient functions fn values before value after /\
 observed_local_return_property pred nl demand ambient pre post fn values before value after).
 assert(forall fn values before value after,recursive_function_returns ambient functions fn values before value after ->R fn values before value after)as All.
 { apply recursive_function_returns_least.
   intros fn values before value after f bs entry addresses middle Found Bind Params Body Return; split.
   - eapply Recursive_function_return; [exact Found|exact Bind|exact Params| |exact Return].
     eapply tagged_tree_runs_call_map; [|exact Body]. intros fn' values' w v after' Run; exact(proj1 Run).
   - eapply(Closed R); [| |exact Found|exact Bind|exact Params|exact Body|exact Return].
     + intros fn' values' w v after' Run; exact(proj1 Run).
     + apply local_observed_contract_returns; intros fn' values' w v after' Run; exact(proj2 Run). }
 apply local_observed_contract_returns; intros fn values before value after Actual; exact(proj2(All fn values before value after Actual)).
Qed.
Theorem recursive_local_observed_machine_contract pred nl demand ambient functions pre post :
 (forall fn,observed_local_partial_contract pred nl demand ambient(recursive_function_returns ambient functions)fn(pre fn)(post fn)) ->
 forall fn,observed_local_partial_contract pred nl demand ambient(machine_returns(recursive_source_machine ambient functions))fn(pre fn)(post fn).
Proof.
 intros Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual.
 apply recursive_machine_returns_sound in Actual; exact(Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual).
Qed.
