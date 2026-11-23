From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume ResourceProduction
  ProduceCPS MemoryFrame.
Import ListNotations.
Set Implicit Arguments.

(* A concrete callee preserves the caller's untransferred ownership. New
   allocations/postcondition resources may extend the returned permissions. *)
Record call_frame_effect (before : world) (consumed : permission) (after : world) : Prop := {
  call_frame_memory : memory_agrees (subtract_perm (wperm before) consumed) (wmem before) (wmem after);
  call_frame_permission : subperm (subtract_perm (wperm before) consumed) (wperm after);
  call_frame_environment : wenv after = wenv before
}.
Lemma assertion_after_call F w pc w' p : assertion_local F -> call_frame_effect w pc w' ->
  subperm p (subtract_perm (wperm w) pc) -> F (wmem w) p -> F (wmem w') p.
Proof.
  intros Local Effect Sub H; apply (Local (wmem w)); [|exact H].
  intros a Ha; apply (call_frame_memory Effect),Sub,Ha.
Qed.
Lemma holds_after_call F w pc w' : assertion_local F -> call_frame_effect w pc w' ->
  holds_in F (transfer w pc) -> holds_in F w'.
Proof.
  intros Local Effect [p [Sub H]]; exists p; split.
  - intros a Ha; apply (call_frame_permission Effect),Sub,Ha.
  - eapply assertion_after_call; eauto.
Qed.
Theorem residual_call_frame pred rho s w pc w' : predicates_local pred -> call_frame_effect w pc w' ->
  symbolic_models pred rho s (transfer w pc) -> symbolic_models pred rho s w'.
Proof.
  intros Local Effect [H [O [G P]]]; split.
  - eapply holds_after_call; [apply heap_local; exact Local|exact Effect|exact H].
  - split.
    + apply Forall_forall; intros r Member.
      apply Forall_forall with (x:=r) in O; [|exact Member].
      eapply holds_after_call; [apply resource_local; exact Local|exact Effect|exact O].
    + split; [rewrite (call_frame_environment Effect); exact G|exact P].
Qed.

(* Coq correction: discard pre-effect NL before evaluating/branching on the
   postcondition. Preserve isHybrid and all residual symbolic components.
   The final updater still receives the original pre-call state separately. *)
Definition call_post_boundary s := with_eta s [].
Theorem call_post_boundary_sound pred nl rho s w pc w' :
  predicates_local pred -> call_frame_effect w pc w' ->
  symbolic_models pred rho (freeze s) (transfer w pc) -> models pred nl rho (call_post_boundary s) w'.
Proof.
  intros Local Effect Frame; apply reattach_updated_nl; [|constructor].
  eapply residual_call_frame; eauto.
Qed.
Lemma call_boundary_keeps_mode s : isHybrid (freeze (call_post_boundary s)) = isHybrid (freeze s).
Proof. reflexivity. Qed.
Lemma call_boundary_keeps_symbolic_state s :
  h (freeze (call_post_boundary s)) = h (freeze s) /\ hopt (freeze (call_post_boundary s)) = hopt (freeze s) /\
  gamma (freeze (call_post_boundary s)) = gamma (freeze s) /\ pi (freeze (call_post_boundary s)) = pi (freeze s) /\
  vcs (call_post_boundary s) = vcs s.
Proof. repeat split; reflexivity. Qed.
Definition produce_call_post check s post log Q := produce_cps check (call_post_boundary s) post log Q.
Theorem produce_call_post_keeps_log check s post log Q : preserves_log Q -> forall v, In v log ->
  In v (snd (produce_call_post check s post log Q)).
Proof. apply produce_cps_keeps_log. Qed.
Theorem produce_call_post_sound pred nl rho check s w consumed w' post pc log Q final :
  symcheck_sound check -> predicates_local pred -> call_frame_effect w consumed w' ->
  symbolic_models pred rho (freeze s) (transfer w consumed) -> heap_wf (freeze s) ->
  production_meaning pred nl rho w' post pc -> subperm pc (wperm w') ->
  disjoint pc (subtract_perm (wperm w) consumed) -> preserves_log Q ->
  produce_call_post check s post log Q = (true,final) -> log_valid pred nl final ->
  exists po, subperm po (subtract_perm (wperm w) consumed) /\ production_success pred nl rho w' po pc Q.
Proof.
  intros Sound Local Effect Frame Wf Post Subpost Disjoint Keep Run Valid.
  pose proof Frame as [[po [Subold Heap]] _].
  assert (heap_meaning pred rho (h (freeze s)) (wmem w') po) as Heap'.
  { eapply assertion_after_call; [apply heap_local; exact Local|exact Effect|exact Subold|exact Heap]. }
  exists po; split; [exact Subold|].
  eapply (@produce_cps_sound post pred nl rho check (call_post_boundary s) w' po pc log Q final);
    try eassumption.
  - eapply call_post_boundary_sound; eauto.
  - intros a H; apply (call_frame_permission Effect),Subold,H.
  - intros a Hpc Hpo; apply (Disjoint a Hpc),Subold,Hpo.
Qed.
