From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame DeclarationCPS ParameterInitialization
 ReadSourceAssertions NLFootprintSupport.
From HybridQCP Require Import SourceEntryWorldTransfer.
Import ListNotations.
Set Implicit Arguments.
Lemma parameters_preserve_unbound_local rho before bs entry addresses :parameters_run rho before bs entry addresses ->
 forall x,~In x(map parameter_name bs) ->wenv entry x=wenv before x.
Proof.
 intro Run; induction Run; intros x Outside; [reflexivity|].
 rewrite IHRun; [|intro Member; apply Outside; right; exact Member].
 change(bind_env(wenv w)(parameter_name b)a x=wenv w x).
 unfold bind_env; destruct(Nat.eq_dec x(parameter_name b)); [|reflexivity].
 exfalso; apply Outside; left; congruence.
Qed.
Theorem parameters_extend_source_locals rho before bs entry addresses names :parameters_run rho before bs entry addresses ->
 (forall x,In x names ->~In x(map parameter_name bs)) ->source_world_extension_on names before entry.
Proof.
 intros Run Unchanged; split.
 - intros a Own; apply(parameters_permissions Run a); left; exact Own.
 - split; [exact(parameters_memory Run)|]. intros x Member a Binding.
   rewrite(parameters_preserve_unbound_local Run x(Unchanged x Member)); exact Binding.
Qed.
Theorem source_precondition_after_parameters pred nl demand rho env before bs entry addresses pre logical :
 predicates_local pred ->nl_demand_sound nl demand ->parameters_run rho before bs entry addresses ->
 (forall x,In x(source_local_names pre) ->~In x(map parameter_name bs)) ->subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho env before pre logical ->
 read_source_meaning pred nl rho env entry pre logical /\subperm logical(wperm entry).
Proof.
 intros Local Demand Run Locals Sub Pre; split.
 - eapply supported_source_world_transfer; [exact Local|exact Demand| |exact Sub|exact Pre].
   eapply parameters_extend_source_locals; eassumption.
 - intros a Own; apply(parameters_permissions Run a); left; apply Sub,Own.
Qed.
