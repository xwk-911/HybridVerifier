From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedSupport ProductionBinders
 ReadSourceAssertions NLFootprintSupport DeclarationCPS TemplateCall.
Import ListNotations.
Set Implicit Arguments.
Definition observed_admission_context pred nl demand(callable:nat->nat->Prop)(entry_pre:nat->list nat->world->Prop)pre post rho vars :=
 forall fn arity,callable fn arity ->(forall x,In x(read_formula_vars(pre fn)++read_formula_vars(post fn)) ->In x vars) ->
 forall values before logical,length values=arity ->finite_world before ->subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before(pre fn)logical ->entry_pre fn values before.
Lemma observed_admission_restrict pred nl demand callable entry_pre pre post rho small large :
 (forall x,In x small ->In x large) ->observed_admission_context pred nl demand callable entry_pre pre post rho large ->
 observed_admission_context pred nl demand callable entry_pre pre post rho small.
Proof. intros Included Context fn arity Typed Vars; apply Context; [exact Typed|intros x H; apply Included,Vars,H]. Qed.
Lemma observed_admission_agree pred nl demand callable entry_pre pre post rho rho' vars :
 agree_on vars rho rho' ->observed_admission_context pred nl demand callable entry_pre pre post rho vars ->
 observed_admission_context pred nl demand callable entry_pre pre post rho' vars.
Proof.
 intros Agree Context fn arity Typed Vars values before logical Count Fin Sub Pre.
 apply(Context fn arity Typed Vars values before logical Count Fin Sub).
 apply(@read_source_agree(pre fn)pred(supported_nl nl demand(wperm before))rho rho' values before logical); [|exact Pre].
 intros x H; apply Agree,Vars,in_or_app; left; exact H.
Qed.
Lemma observed_admission_append_left pred nl demand callable entry_pre pre post rho left right :
 observed_admission_context pred nl demand callable entry_pre pre post rho(left++right) ->
 observed_admission_context pred nl demand callable entry_pre pre post rho left.
Proof. apply observed_admission_restrict; intros x H; apply in_or_app; left; exact H. Qed.
Lemma observed_admission_append_right pred nl demand callable entry_pre pre post rho left right :
 observed_admission_context pred nl demand callable entry_pre pre post rho(left++right) ->
 observed_admission_context pred nl demand callable entry_pre pre post rho right.
Proof. apply observed_admission_restrict; intros x H; apply in_or_app; right; exact H. Qed.
Lemma observed_admission_fresh pred nl demand callable entry_pre pre post rho rho' vars n :
 below n vars ->agrees_below n rho rho' ->observed_admission_context pred nl demand callable entry_pre pre post rho vars ->
 observed_admission_context pred nl demand callable entry_pre pre post rho' vars.
Proof. intros Bound Fresh; apply observed_admission_agree; exact(@bounded_agreement n vars rho rho' Bound Fresh). Qed.
