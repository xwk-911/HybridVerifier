From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions ConditionalEval MemoryFrame ScopeExitCPS ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup.
From HybridQCP Require Import SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Lemma evaluates_permission_extension rho w w' e value :
 (forall a,wmem w a=wmem w' a) ->subperm(wperm w)(wperm w') ->wenv w=wenv w' ->
 evaluates rho w e value ->evaluates rho w' e value.
Proof.
 intros Mem Sub Env Eval; induction Eval.
 - constructor.
 - eapply Eval_local; [rewrite <-Env; exact H|apply Sub,H0|exact H1|rewrite <-Mem; exact H2].
 - eapply Eval_read; [exact IHEval|apply Sub,H|exact H0|rewrite <-Mem; exact H1].
 - constructor; exact IHEval.
 - constructor; assumption.
Qed.
Lemma cevaluates_permission_extension rho w w' e value :
 (forall a,wmem w a=wmem w' a) ->subperm(wperm w)(wperm w') ->wenv w=wenv w' ->
 cevaluates rho w e value ->cevaluates rho w' e value.
Proof.
 intros Mem Sub Env Eval; induction Eval.
 - constructor; eapply evaluates_permission_extension; eassumption.
 - eapply CE_if_true; eassumption.
 - eapply CE_if_false; eassumption.
 - constructor; assumption.
 - constructor; assumption.
 - eapply CE_read; [exact IHEval|apply Sub,H|exact H0|rewrite <-Mem; exact H1].
Qed.
Lemma cleanup_same_memory w slots saved after :parameters_cleanup w slots saved after ->
 forall w' after',(forall a,wmem w a=wmem w' a) ->parameters_cleanup w' slots saved after' ->
 forall a,wmem after a=wmem after' a.
Proof.
 intro Run; induction Run; intros w' after' Mem Other; inversion Other; subst.
 - exact Mem.
 - apply IHRun with(middle0); [|assumption].
   inversion H; subst.
   match goal with L:concrete_leave w' address T saved middle0 |- _ => inversion L; subst end.
   cbn; intro a; unfold released_memory.
   destruct(Nat.eq_dec a address); [reflexivity|apply Mem].
Qed.
Theorem cleanup_restriction_correspondence w frame slots saved restricted after :
 parameters_cleanup(world_without_permission w frame)slots saved restricted ->
 parameters_cleanup w slots saved after ->
 (forall a,wmem restricted a=wmem after a) /\wenv restricted=wenv after /\
 (forall a,wperm restricted a <->wperm after a /\~frame a).
Proof.
 intros Small Full; split.
 - exact(@cleanup_same_memory (world_without_permission w frame) slots saved restricted Small w after (fun a=>eq_refl) Full).
 - split.
   + rewrite(parameters_cleanup_environment Small),(parameters_cleanup_environment Full); reflexivity.
   + intro a; rewrite(parameters_cleanup_permissions Small a),(parameters_cleanup_permissions Full a); cbn; tauto.
Qed.
