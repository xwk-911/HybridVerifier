From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame DeclarationCPS ScopeExitCPS ParameterInitialization.
From HybridQCP Require Import ParameterCleanup.
Import ListNotations.
Set Implicit Arguments.
Definition initialized_parameter_slots bs (addresses:list nat) :=combine addresses(map parameter_type bs).
Lemma parameter_slots_addresses rho before bs entry addresses :parameters_run rho before bs entry addresses ->
 map fst(initialized_parameter_slots bs addresses)=addresses.
Proof. intro Run; induction Run; cbn; [reflexivity|f_equal; exact IHRun]. Qed.
Lemma initialized_parameter_slots_live rho before bs entry addresses :parameters_run rho before bs entry addresses ->
 Forall(parameter_slot_live entry)(initialized_parameter_slots bs addresses).
Proof.
 intro Run; induction Run; [constructor|]. cbn; constructor; [|exact IHRun].
 assert(wperm(parameter_world w(parameter_name b)(parameter_type b)a(denote rho(parameter_value b)))a)as Own by(right; reflexivity).
 split.
 - apply(parameters_permissions Run a); left; exact Own.
 - split; [exact(proj1 H)|]. exists(Some(denote rho(parameter_value b))).
   change(wmem after a=Some(parameter_type b,Some(denote rho(parameter_value b)))).
   pose proof(parameters_memory Run a Own)as Equal.
   cbn in Equal; rewrite <-Equal; cbn; unfold write; destruct(Nat.eq_dec a a); congruence.
Qed.
Theorem initialized_parameters_cleanup_progress rho before bs entry addresses :parameters_run rho before bs entry addresses ->
 exists after,parameters_cleanup entry(initialized_parameter_slots bs addresses)(wenv before)after.
Proof.
 intro Run; apply parameters_cleanup_progress.
 - rewrite(parameter_slots_addresses Run); exact(proj2(parameters_fresh Run)).
 - exact(initialized_parameter_slots_live Run).
Qed.
Theorem parameter_cleanup_preserves_caller_frame rho before bs entry addresses returned after frame :
 parameters_run rho before bs entry addresses ->
 parameters_cleanup returned(initialized_parameter_slots bs addresses)(wenv before)after ->
 subperm frame(wperm before) ->subperm frame(wperm returned) ->
 wenv after=wenv before /\subperm frame(wperm after) /\memory_agrees frame(wmem returned)(wmem after).
Proof.
 intros Run Cleanup Caller Live; split; [apply(parameters_cleanup_environment Cleanup)|].
 eapply parameters_cleanup_frame; [exact Cleanup|exact Live|].
 intros a Own InSlots; rewrite(parameter_slots_addresses Run)in InSlots.
 exact(proj1(parameters_fresh Run)a InSlots(Caller a Own)).
Qed.
