From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame TemplateCall HybridCallBoundary DeclarationCPS FiniteExecution LoopPrefixes SeparatedSourceExit.
From HybridQCP Require Import RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Definition frame_projected_returns (frame:permission)(impl:function_semantics) :function_semantics :=
 fun fn args small value small_after=>exists full after,
 frame_restricted_world frame small full /\impl fn args full value after /\frame_restricted_world frame small_after after.
Theorem actual_call_projects frame impl fn args small full value after protected :
 frame_restricted_world frame small full ->impl fn args full value after ->
 protected_call_effect full protected after ->subperm frame protected ->
 frame_projected_returns frame impl fn args small value(world_without_permission after frame).
Proof.
 intros Before Actual Effect Include; exists full,after; split; [exact Before|]. split; [exact Actual|].
 apply restrict_world_initial; intros a Own; apply(protected_permission Effect),Include,Own.
Qed.
Theorem restricted_protected_effect frame small full small_after after protected retained :
 frame_restricted_world frame small full ->frame_restricted_world frame small_after after ->
 protected_call_effect full protected after ->subperm retained protected ->disjoint retained frame ->
 protected_call_effect small retained small_after.
Proof.
 intros Before After Effect Include Apart; destruct Before as[OwnedB MemB EnvB PermB]; destruct After as[OwnedA MemA EnvA PermA].
 constructor.
 - intros a Own; rewrite MemB,MemA; apply(protected_memory Effect),Include,Own.
 - intros a Own; apply PermA; split; [apply(protected_permission Effect),Include,Own|exact(Apart a Own)].
 - rewrite EnvA,EnvB; exact(protected_environment Effect).
Qed.
Definition bounded_permission(p:permission) :=exists bound,forall a,bound<=a ->~p a.
Lemma subpermission_finite_world frame w :finite_world w ->subperm frame(wperm w) ->bounded_permission frame.
Proof.
 intros[b Fin]Sub; exists b; intros a Big Own; apply(proj2(Fin a Big)),Sub,Own.
Qed.
Lemma restricted_world_finite frame small full :frame_restricted_world frame small full ->
 bounded_permission frame ->finite_world small ->finite_world full.
Proof.
 intros Rel[bf Frame][bs Small]; destruct Rel as[Owned Mem Env Perm].
 exists(Nat.max bf bs); intros a Big; destruct(Small a ltac:(lia))as[Empty NotOwned]; split.
 - rewrite <-Mem; exact Empty.
 - intro Own; apply NotOwned,Perm; split; [exact Own|apply Frame; lia].
Qed.
Lemma restriction_finite frame small full :frame_restricted_world frame small full ->finite_world full ->finite_world small.
Proof.
 intros Rel[b Fin]; destruct Rel as[Owned Mem Env Perm]; exists b; intros a Big; destruct(Fin a Big)as[Empty NotOwned]; split.
 - rewrite Mem; exact Empty.
 - intro Own; apply NotOwned; exact(proj1(proj1(Perm a)Own)).
Qed.
Theorem projected_calls_finite frame impl :bounded_permission frame ->functions_preserve_finiteness impl ->
 functions_preserve_finiteness(frame_projected_returns frame impl).
Proof.
 intros Frame Fin fn args small value small_after SmallFinite[full[after[Before[Actual After]]]].
 eapply restriction_finite; [exact After|]. eapply Fin; [|exact Actual].
 eapply restricted_world_finite; eassumption.
Qed.
Theorem projected_calls_environment frame impl :calls_preserve_environment impl ->
 calls_preserve_environment(frame_projected_returns frame impl).
Proof.
 intros Env fn args small value small_after[full[after[Before[Actual After]]]].
 rewrite(restricted_environment After),(restricted_environment Before); eapply Env; exact Actual.
Qed.
