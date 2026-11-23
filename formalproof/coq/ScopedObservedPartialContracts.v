From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ProductionBinders QuantifiedSupport
 ReadSourceAssertions NLFootprintSupport TemplateCall CallBoundary HybridCallBoundary ObservedSupportedCallFrame
 CallParameterBinding TaggedSourceTree ParameterInitialization ParameterCleanupEntry InitializedReturningEntry FunctionReturnCleanup SourceFunctionDispatch
 RecursiveFunctionReturns RecursiveSourceMachine RecursiveSourceMachineSoundness CallPrefixSafety.
Import ListNotations.
Set Implicit Arguments.
Definition source_valuation_scope globals ambient rho :=agree_on globals ambient rho.
Lemma source_scope_fresh globals ambient rho rho' n :below n globals ->source_valuation_scope globals ambient rho ->
 agrees_below n rho rho' ->source_valuation_scope globals ambient rho'.
Proof.
 intros Bound Scope Fresh x InScope; transitivity(rho x); [apply Scope,InScope|].
 exact(@bounded_agreement n globals rho rho' Bound Fresh x InScope).
Qed.
Definition observed_scoped_partial_contract pred nl demand globals ambient(impl:function_semantics)fn pre post :=
 forall rho values before logical private value after,
 source_valuation_scope globals ambient rho ->
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 impl fn values before value after ->protected_call_effect before private after /\exists returned,
 read_source_meaning pred nl rho(value::values)after post returned /\subperm returned(wperm after) /\disjoint returned private.
Lemma observed_contract_implies_scoped pred nl demand globals ambient impl fn pre post :
 observed_supported_partial_contract pred nl demand impl fn pre post ->observed_scoped_partial_contract pred nl demand globals ambient impl fn pre post.
Proof. intros Contract rho values before logical private value after Scope Sub Private Apart Pre Actual; exact(Contract rho values before logical private value after Sub Private Apart Pre Actual). Qed.
Definition observed_scoped_return_property pred nl demand globals ambient pre post :function_semantics :=fun fn values before value after=>
 forall rho logical private,source_valuation_scope globals ambient rho ->subperm logical(wperm before) ->
 subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before(pre fn)logical ->
 protected_call_effect before private after /\exists returned,
 read_source_meaning pred nl rho(value::values)after(post fn)returned /\subperm returned(wperm after) /\disjoint returned private.
Lemma observed_scoped_contract_returns pred nl demand globals ambient impl pre post :
 (forall fn,observed_scoped_partial_contract pred nl demand globals ambient impl fn(pre fn)(post fn)) <->
 forall fn values before value after,impl fn values before value after ->observed_scoped_return_property pred nl demand globals ambient pre post fn values before value after.
Proof.
 split.
 - intros Contracts fn values before value after Actual rho logical private Scope Sub Private Apart Pre; exact(Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual).
 - intros All fn rho values before logical private value after Scope Sub Private Apart Pre Actual; exact(All fn values before value after Actual rho logical private Scope Sub Private Apart Pre).
Qed.
Lemma observed_scoped_contract_subrelation pred nl demand globals ambient small large fn pre post :
 (forall fn values before value after,small fn values before value after ->large fn values before value after) ->
 observed_scoped_partial_contract pred nl demand globals ambient large fn pre post ->
 observed_scoped_partial_contract pred nl demand globals ambient small fn pre post.
Proof.
 intros Included Contract rho values before logical private value after Scope Sub Private Apart Pre Actual.
 eapply Contract; [exact Scope|exact Sub|exact Private|exact Apart|exact Pre|apply Included,Actual].
Qed.
(* This is the least-return closure principle. Its local-step premise must
   still be instantiated by the actual checked declaration theorem; it is
   not a trusted interface for internal functions. *)
Theorem recursive_scoped_observed_contract_closure pred nl demand globals ambient functions pre post :
 (forall R:function_semantics,
 (forall fn values before value after,R fn values before value after ->recursive_function_returns ambient functions fn values before value after) ->
 (forall fn,observed_scoped_partial_contract pred nl demand globals ambient R fn(pre fn)(post fn)) ->
 forall fn values before value after f bs entry addresses middle,
 functions fn=Some f ->bind_call_parameters(function_formals f)values=Some bs ->parameters_run ambient before bs entry addresses ->
 tagged_tree_runs R ambient entry(function_body f)middle ->
 return_cleanup_executes ambient middle(function_return f)(literal_cleanup_slots(initialized_parameter_slots bs addresses))(wenv before)value after ->
 observed_scoped_return_property pred nl demand globals ambient pre post fn values before value after) ->
 forall fn,observed_scoped_partial_contract pred nl demand globals ambient(recursive_function_returns ambient functions)fn(pre fn)(post fn).
Proof.
 intro Closed.
 set(R:=fun fn values before value after=>recursive_function_returns ambient functions fn values before value after /\
 observed_scoped_return_property pred nl demand globals ambient pre post fn values before value after).
 assert(forall fn values before value after,recursive_function_returns ambient functions fn values before value after ->R fn values before value after)as All.
 { apply recursive_function_returns_least.
   intros fn values before value after f bs entry addresses middle Found Bind Params Body Return; split.
   - eapply Recursive_function_return; [exact Found|exact Bind|exact Params| |exact Return].
     eapply tagged_tree_runs_call_map; [|exact Body]. intros fn' values' w v after' Run; exact(proj1 Run).
   - eapply(Closed R); [| |exact Found|exact Bind|exact Params|exact Body|exact Return].
     + intros fn' values' w v after' Run; exact(proj1 Run).
     + apply observed_scoped_contract_returns; intros fn' values' w v after' Run; exact(proj2 Run). }
 apply observed_scoped_contract_returns; intros fn values before value after Actual; exact(proj2(All fn values before value after Actual)).
Qed.
Theorem recursive_scoped_observed_machine_contract pred nl demand globals ambient functions pre post :
 (forall fn,observed_scoped_partial_contract pred nl demand globals ambient(recursive_function_returns ambient functions)fn(pre fn)(post fn)) ->
 forall fn,observed_scoped_partial_contract pred nl demand globals ambient(machine_returns(recursive_source_machine ambient functions))fn(pre fn)(post fn).
Proof.
 intros Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual.
 apply recursive_machine_returns_sound in Actual; exact(Contracts fn rho values before logical private value after Scope Sub Private Apart Pre Actual).
Qed.
