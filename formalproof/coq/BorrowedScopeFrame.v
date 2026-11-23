From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame DeclarationCPS ScopeExitCPS ParameterCleanup HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
(* Scope steps may change the environment. Restoration is proved separately;
   no equality of environments is assumed for allocation or release. *)
Definition borrowed_memory_effect before borrowed after :=
 memory_agrees borrowed(wmem before)(wmem after) /\subperm borrowed(wperm after).
Lemma borrowed_memory_effect_compose before middle after borrowed :
 borrowed_memory_effect before borrowed middle ->borrowed_memory_effect middle borrowed after ->
 borrowed_memory_effect before borrowed after.
Proof. intros[M1 P1][M2 P2]; split; [intros a H; rewrite(M1 a H); apply M2,H|exact P2]. Qed.
Lemma protected_effect_memory before borrowed after :
 protected_call_effect before borrowed after ->borrowed_memory_effect before borrowed after.
Proof. intros[M P E]; split; assumption. Qed.
Lemma restored_memory_effect before borrowed after :
 borrowed_memory_effect before borrowed after ->wenv after=wenv before ->protected_call_effect before borrowed after.
Proof. intros[M P]E; constructor; assumption. Qed.
Theorem borrowed_declaration_memory before after x T address borrowed :
 concrete_declare before x T address after ->subperm borrowed(wperm before) ->borrowed_memory_effect before borrowed after.
Proof.
 intros Step Sub; inversion Step; subst. destruct H as[Nonzero[Empty Fresh]]. split.
 - apply allocated_memory_preserves; assumption.
 - intros a Own; left; apply Sub,Own.
Qed.
Theorem borrowed_leave_memory before after address T saved borrowed :
 concrete_leave before address T saved after ->subperm borrowed(wperm after) ->borrowed_memory_effect before borrowed after.
Proof.
 intros Step Sub; split; [|exact Sub]. inversion Step; subst.
 intros a Own; cbn; unfold released_memory; destruct(Nat.eq_dec a address)as[Eq|Ne]; [|reflexivity].
 subst a; exfalso; exact(proj2(Sub address Own)eq_refl).
Qed.
Theorem borrowed_cleanup_memory before slots saved after borrowed :
 parameters_cleanup before slots saved after ->subperm borrowed(wperm after) ->borrowed_memory_effect before borrowed after.
Proof.
 intros Cleanup Sub; split; [|exact Sub]. intros a Own; symmetry; apply(parameters_cleanup_memory Cleanup).
 exact(proj2(proj1(parameters_cleanup_permissions Cleanup a)(Sub a Own))).
Qed.
Theorem borrowed_cleanup_restored before slots saved after borrowed :
 parameters_cleanup before slots saved after ->subperm borrowed(wperm after) ->saved=wenv before ->
 protected_call_effect before borrowed after.
Proof.
 intros Cleanup Sub Saved; apply restored_memory_effect.
 - eapply borrowed_cleanup_memory; eassumption.
 - rewrite(parameters_cleanup_environment Cleanup); exact Saved.
Qed.
Theorem borrowed_local_scope_effect before entered middle after x T address borrowed :
 concrete_declare before x T address entered ->subperm borrowed(wperm before) ->
 borrowed_memory_effect entered borrowed middle ->
 concrete_leave middle address T(wenv before)after ->subperm borrowed(wperm after) ->
 protected_call_effect before borrowed after.
Proof.
 intros Declare Sub Body Leave Remaining; apply restored_memory_effect.
 - eapply borrowed_memory_effect_compose; [eapply borrowed_declaration_memory; eassumption|].
   eapply borrowed_memory_effect_compose; [exact Body|eapply borrowed_leave_memory; eassumption].
 - inversion Leave; reflexivity.
Qed.
