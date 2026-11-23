From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState CallPrefixSafety RecursiveSourceMachine SourceFunctionDispatch.
From HybridQCPWork Require Import OpenRecursiveReturns OpenRecursiveMachine OpenRecursiveMachineCompleteness OpenRecursiveEntrySafety.
Import ListNotations.
Unset Implicit Arguments.
Theorem open_foreign_prefix_embed rho functions external_names E fn args before count current stack :
 functions fn=None ->external_names fn ->call_prefix E count(call_initial E fn args before)current ->
 call_prefix(open_recursive_machine rho functions external_names E)(S count)
  (OR_internal(RC_dispatch fn args before,stack))(OR_external fn args before current stack).
Proof.
 intros Unknown Declared Prefix; econstructor; [reflexivity|apply ORS_enter; assumption|].
 apply open_external_prefix_lift,Prefix.
Qed.
Theorem open_foreign_call_safe_iff rho functions external_names E fn args before :
 functions fn=None ->external_names fn ->
 (machine_call_safe(open_recursive_machine rho functions external_names E)fn args before <->machine_call_safe E fn args before).
Proof.
 intros Unknown Declared; split.
 - intros Safe count current Prefix.
   pose proof(open_foreign_prefix_embed rho functions external_names E fn args before count current [] Unknown Declared Prefix)as Embedded.
   destruct(Safe(S count)(OR_external fn args before current [])Embedded)as[[value[after Impossible]]|[Pending[next Step]]]; [discriminate|].
   inversion Step; subst.
   + right; split; [assumption|eexists; eassumption].
   + left; eexists; eexists; eassumption.
 - intro Safe.
   eapply(open_recursive_entry_certified_safe
    (fun called values initial=>called=fn /\values=args /\initial=before)rho functions external_names E fn args before).
   + intros called values initial[Call[Args Initial]]; subst called values initial; rewrite Unknown; auto.
   + auto.
Qed.
Theorem open_foreign_machine_returns_iff rho functions external_names E fn args before value after :
 functions fn=None ->external_names fn ->
 (machine_returns(open_recursive_machine rho functions external_names E)fn args before value after <->
  machine_returns E fn args before value after).
Proof.
 intros Unknown Declared; rewrite open_recursive_machine_returns_iff.
 rewrite open_recursive_returns_external_iff; [tauto|exact Unknown].
Qed.
Theorem open_spinning_foreign_safe rho fn args before :
 machine_call_safe(open_recursive_machine rho(fun _=>None)(fun _=>True)spinning_call_machine)fn args before.
Proof.
 apply(open_foreign_call_safe_iff rho(fun _=>None)(fun _=>True)spinning_call_machine fn args before);
 try reflexivity; try exact I; apply spinning_call_machine_safe.
Qed.
Theorem open_spinning_foreign_has_no_return rho fn args before value after :
 ~machine_returns(open_recursive_machine rho(fun _=>None)(fun _=>True)spinning_call_machine)fn args before value after.
Proof.
 rewrite(open_foreign_machine_returns_iff rho(fun _=>None)(fun _=>True)spinning_call_machine fn args before value after);
 try reflexivity; try exact I; apply spinning_call_has_no_return.
Qed.
Theorem open_stuck_foreign_unsafe rho fn args before :
 ~machine_call_safe(open_recursive_machine rho(fun _=>None)(fun _=>True)stuck_call_machine)fn args before.
Proof.
 rewrite(open_foreign_call_safe_iff rho(fun _=>None)(fun _=>True)stuck_call_machine fn args before);
 try reflexivity; try exact I; apply stuck_call_machine_unsafe.
Qed.
Theorem open_unknown_procedure_unsafe rho functions external_names E fn args before :
 functions fn=None ->~external_names fn ->
 ~machine_call_safe(open_recursive_machine rho functions external_names E)fn args before.
Proof.
 intros Unknown Undeclared Safe; destruct(Safe 0 _(CP_zero _ _))as[[value[after Impossible]]|[Pending[next Step]]]; [discriminate|].
 inversion Step; subst.
 - match goal with Internal:recursive_step _ _ _ _ |- _=>inversion Internal; subst; congruence end.
 - contradiction.
Qed.
