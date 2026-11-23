From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS Expressions ConditionalEval QuantifiedSupport ScopeExitCPS
 ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup.
Import ListNotations.
Set Implicit Arguments.
Lemma concrete_leave_unique w address T saved a b :concrete_leave w address T saved a ->concrete_leave w address T saved b ->a=b.
Proof. intros A B; inversion A; inversion B; reflexivity. Qed.
Theorem parameters_cleanup_deterministic w slots saved a :parameters_cleanup w slots saved a ->
 forall b,parameters_cleanup w slots saved b ->a=b.
Proof.
 intro A; induction A; intros b B; inversion B; subst; [reflexivity|].
 assert(middle=middle0)by(eapply concrete_leave_unique; eassumption); subst middle0.
 apply IHA; assumption.
Qed.
Theorem return_cleanup_deterministic rho w expression slots saved value after value1 after1 :
 return_cleanup_executes rho w expression slots saved value after ->return_cleanup_executes rho w expression slots saved value1 after1 ->
 value=value1 /\after=after1.
Proof.
 intros[Eval Cleanup][Eval1 Cleanup1]; split.
 - eapply cevaluates_deterministic; eassumption.
 - eapply parameters_cleanup_deterministic; eassumption.
Qed.
Lemma return_cleanup_agree rho rho1 w expression slots saved value after :
 agree_on(cexpr_vars expression++cleanup_slot_vars slots)rho rho1 ->
 return_cleanup_executes rho w expression slots saved value after ->return_cleanup_executes rho1 w expression slots saved value after.
Proof.
 intros Agree[Eval Cleanup]; apply agree_app in Agree as[E S]; split.
 - eapply cevaluates_agree; eassumption.
 - rewrite <-(@cleanup_slot_values_agree rho rho1 slots S); exact Cleanup.
Qed.
