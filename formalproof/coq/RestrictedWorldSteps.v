From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame PredicateConsume ResourceProduction DeclarationCPS ScopeExitCPS SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Record frame_restricted_world (frame:permission)(small full:world) :Prop := {
 restricted_frame_owned:subperm frame(wperm full);
 restricted_memory:forall a,wmem small a=wmem full a;
 restricted_environment:wenv small=wenv full;
 restricted_permissions:forall a,wperm small a <->wperm full a /\~frame a
}.
Lemma restrict_world_initial frame w :subperm frame(wperm w) ->frame_restricted_world frame(world_without_permission w frame)w.
Proof. intro Sub; constructor; [exact Sub|intro a; reflexivity|reflexivity|intro a; reflexivity]. Qed.
Theorem restricted_write_step frame small full address T value after :
 frame_restricted_world frame small full ->wperm small address ->concrete_write full address T value after ->
 exists small_after,concrete_write small address T value small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Rel Own Run; destruct Rel as[Frame Mem Env Perm]; inversion Run; subst.
 exists(written_world small address T value); split.
 - econstructor; [exact Own|eassumption|rewrite Mem; eassumption].
 - constructor; cbn.
   + exact Frame.
   + intro a; unfold write; destruct(Nat.eq_dec a address); [reflexivity|apply Mem].
   + exact Env.
   + exact Perm.
Qed.
Theorem restricted_declare_step frame small full x T address after :
 frame_restricted_world frame small full ->concrete_declare full x T address after ->
 exists small_after,concrete_declare small x T address small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Rel Run; destruct Rel as[Frame Mem Env Perm]; inversion Run; subst.
 destruct H as[Nonzero[Empty Fresh]].
 assert(~frame address)as Outside by(intro Own; apply Fresh,Frame,Own).
 exists(allocated_world small x T address); split.
 - constructor; split; [exact Nonzero|]. split; [rewrite Mem; exact Empty|].
   intro Own; apply Fresh; exact(proj1(proj1(Perm address)Own)).
 - constructor; cbn.
   + intros a Own; left; apply Frame,Own.
   + intro a; unfold allocated_memory; destruct(Nat.eq_dec a address); [reflexivity|apply Mem].
   + rewrite Env; reflexivity.
   + intro a; unfold union_perm; rewrite Perm; split.
     * intros[[Own Away]|Equal]; [tauto|subst a; tauto].
     * intros[[Own|Equal]Away]; [left; tauto|right; exact Equal].
Qed.
Theorem restricted_leave_step frame small full address T saved after :
 frame_restricted_world frame small full ->wperm small address ->concrete_leave full address T saved after ->
 exists small_after,concrete_leave small address T saved small_after /\frame_restricted_world frame small_after after.
Proof.
 intros Rel Own Run; destruct Rel as[Frame Mem Env Perm]; inversion Run; subst.
 assert(~frame address)as Outside by exact(proj2(proj1(Perm address)Own)).
 exists(released_world small address saved); split.
 - econstructor; [exact Own|eassumption|rewrite Mem; eassumption].
 - constructor; cbn.
   + intros a InFrame; split; [apply Frame,InFrame|intro Equal; subst a; exact(Outside InFrame)].
   + intro a; unfold released_memory; destruct(Nat.eq_dec a address); [reflexivity|apply Mem].
   + reflexivity.
   + intro a; unfold without; rewrite Perm; tauto.
Qed.
