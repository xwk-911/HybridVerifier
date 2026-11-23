From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ProductionBinders QuantifiedSupport
 ReadSourceAssertions NLFootprintSupport TemplateCall HybridCallBoundary ObservedSupportedCallFrame.
Import ListNotations.
Set Implicit Arguments.
Definition observed_contract_at pred nl demand(impl:function_semantics)rho fn pre post :=
 forall values before logical private value after,
 subperm logical(wperm before) ->subperm private(wperm before) ->disjoint logical private ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 impl fn values before value after ->protected_call_effect before private after /\exists returned,
 read_source_meaning pred nl rho(value::values)after post returned /\subperm returned(wperm after) /\disjoint returned private.
Lemma universal_observed_contract_at pred nl demand impl rho fn pre post :
 observed_supported_partial_contract pred nl demand impl fn pre post ->observed_contract_at pred nl demand impl rho fn pre post.
Proof. intros Contract; exact(Contract rho). Qed.
Lemma observed_contract_at_agree pred nl demand impl rho rho' fn pre post :
 agree_on(read_formula_vars pre++read_formula_vars post)rho rho' ->
 observed_contract_at pred nl demand impl rho fn pre post ->observed_contract_at pred nl demand impl rho' fn pre post.
Proof.
 intros Agree Contract values before logical private value after Sub Private Apart Pre Actual.
 apply agree_app in Agree as[PreAgree PostAgree].
 assert(read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical)as Pre0.
 { apply(@read_source_agree pre pred(supported_nl nl demand(wperm before))rho rho' values before logical PreAgree); exact Pre. }
 destruct(Contract values before logical private value after Sub Private Apart Pre0 Actual)as[Effect[returned[Post[Included Separate]]]].
 split; [exact Effect|]. exists returned; split; [|auto].
 apply(@read_source_agree post pred nl rho rho'(value::values)after returned PostAgree); exact Post.
Qed.
(* A context exports contracts exactly for source assertion variables in its
   finite variable list. It places no bound on unrelated function declarations. *)
Definition observed_contract_context pred nl demand impl pre post rho vars :=
 forall fn,(forall x,In x(read_formula_vars(pre fn)++read_formula_vars(post fn)) ->In x vars) ->
 observed_contract_at pred nl demand impl rho fn(pre fn)(post fn).
Lemma observed_context_restrict pred nl demand impl pre post rho small large :
 (forall x,In x small ->In x large) ->observed_contract_context pred nl demand impl pre post rho large ->
 observed_contract_context pred nl demand impl pre post rho small.
Proof. intros Included Context fn Vars; apply Context; intros x V; apply Included,Vars,V. Qed.
Lemma observed_context_agree pred nl demand impl pre post rho rho' vars :
 agree_on vars rho rho' ->observed_contract_context pred nl demand impl pre post rho vars ->
 observed_contract_context pred nl demand impl pre post rho' vars.
Proof.
 intros Agree Context fn Vars; eapply observed_contract_at_agree; [|apply Context,Vars].
 intros x V; apply Agree,Vars,V.
Qed.
Lemma observed_context_append_left pred nl demand impl pre post rho left right :
 observed_contract_context pred nl demand impl pre post rho(left++right) ->observed_contract_context pred nl demand impl pre post rho left.
Proof. apply observed_context_restrict; intros x V; apply in_or_app; left; exact V. Qed.
Lemma observed_context_append_right pred nl demand impl pre post rho left right :
 observed_contract_context pred nl demand impl pre post rho(left++right) ->observed_contract_context pred nl demand impl pre post rho right.
Proof. apply observed_context_restrict; intros x V; apply in_or_app; right; exact V. Qed.
Lemma observed_context_fresh pred nl demand impl pre post rho rho' vars n :
 below n vars ->agrees_below n rho rho' ->observed_contract_context pred nl demand impl pre post rho vars ->
 observed_contract_context pred nl demand impl pre post rho' vars.
Proof. intros Bound Fresh; apply observed_context_agree; exact(@bounded_agreement n vars rho rho' Bound Fresh). Qed.
Lemma universal_observed_context pred nl demand impl pre post rho vars :
 (forall fn,observed_supported_partial_contract pred nl demand impl fn(pre fn)(post fn)) ->
 observed_contract_context pred nl demand impl pre post rho vars.
Proof. intros Contracts fn Vars; exact(Contracts fn rho). Qed.
