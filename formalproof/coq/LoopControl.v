From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS Expressions ConditionalEval.
Import ListNotations.
Set Implicit Arguments.

(* The final Boolean rule in GVC0 Fig. A9 / Typst 7.4. The recovery check
   is frozen at the ACTUAL ENTRY, not at the arbitrary invariant/body state.
   Its goal is an actual safe evaluation to false, not mere absence of a true
   evaluation (which would also hold for an invalid read). *)
Definition loop_exit_goal guard rho w := cevaluates rho w guard 0.
Definition combine_loop s loc guard (body after : bool) log :=
  if isHybrid (freeze s) then
    let log' := if negb body && after
      then snd (addcheck s loc (loop_exit_goal guard) log) else log in
    ((negb body || after) && (body || after),log')
  else (body && after,log).
Lemma combine_loop_keeps_log s loc guard body after log v :
  In v log -> In v (snd (combine_loop s loc guard body after log)).
Proof. unfold combine_loop; destruct (isHybrid (freeze s)),body,after; cbn; auto. Qed.
Lemma combine_loop_after_success s loc guard body after log final :
  combine_loop s loc guard body after log=(true,final) -> after=true.
Proof. unfold combine_loop; destruct (isHybrid (freeze s)),body,after; cbn; congruence. Qed.
Theorem combine_loop_sound pred nl rho s w loc guard body after log final :
  models pred nl rho s w -> combine_loop s loc guard body after log=(true,final) ->
  log_valid pred nl final -> after=true /\
    (body=false -> cevaluates rho w guard 0) /\
    (isHybrid (freeze s)=false -> body=true).
Proof.
  intros Model Run Valid; unfold combine_loop in Run.
  destruct (isHybrid (freeze s)) eqn:Mode; destruct body,after; cbn in Run; try discriminate;
    inversion Run; subst final.
  - split; [reflexivity|]. split; intros E; discriminate.
  - split; [reflexivity|]. split; [intro Unchecked|intros E; discriminate].
    exact (@addcheck_log_requires_frozen_goal pred nl s loc (loop_exit_goal guard) log Valid rho w Model).
  - split; [reflexivity|]. split; [intros E; discriminate|reflexivity].
Qed.
Corollary reachable_loop_body_must_succeed pred nl rho s w loc guard body after log final value :
  models pred nl rho s w -> cevaluates rho w guard value -> value<>0 ->
  combine_loop s loc guard body after log=(true,final) -> log_valid pred nl final -> body=true.
Proof.
  intros Model Guard Nonzero Run Valid.
  destruct (@combine_loop_sound pred nl rho s w loc guard body after log final Model Run Valid) as [_ [FalseGuard _]].
  destruct body; [reflexivity|]. exfalso; apply Nonzero.
  eapply cevaluates_deterministic; [exact Guard|apply FalseGuard; reflexivity].
Qed.

(* Thread both proof attempts through the GLOBAL log. A failed body's checks
   are retained; they are not erased when the after-loop attempt succeeds. *)
Definition log_attempt := list hybrid_vc -> bool * list hybrid_vc.
Definition attempt_keeps_log (attempt : log_attempt) := forall log v,
  In v log -> In v (snd (attempt log)).
Definition loop_checks s loc guard (body after : log_attempt) log :=
  let '(rb,lb) := body log in let '(ra,la) := after lb in combine_loop s loc guard rb ra la.
Lemma loop_checks_keeps_log s loc guard body after log v :
  attempt_keeps_log body -> attempt_keeps_log after ->
  In v log -> In v (snd (loop_checks s loc guard body after log)).
Proof.
  intros B A H; unfold loop_checks.
  specialize (B log v H); destruct (body log) as [rb lb]; cbn in B.
  specialize (A lb v B); destruct (after lb) as [ra la]; cbn in A.
  apply combine_loop_keeps_log,A.
Qed.
Theorem loop_checks_sound pred nl rho s w loc guard body after log final :
  models pred nl rho s w -> attempt_keeps_log after ->
  loop_checks s loc guard body after log=(true,final) -> log_valid pred nl final ->
  exists rb lb la, body log=(rb,lb) /\ after lb=(true,la) /\
    log_valid pred nl lb /\ log_valid pred nl la /\
    (rb=false -> cevaluates rho w guard 0) /\
    (isHybrid (freeze s)=false -> rb=true).
Proof.
  intros Model Keep Run Valid; unfold loop_checks in Run.
  destruct (body log) as [rb lb] eqn:B; destruct (after lb) as [ra la] eqn:A.
  destruct (@combine_loop_sound pred nl rho s w loc guard rb ra la final Model Run Valid)
    as [-> [FalseGuard Precise]].
  assert (log_valid pred nl la) as ValidA.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    pose proof (@combine_loop_keeps_log s loc guard rb true la v H) as K; rewrite Run in K; exact K. }
  assert (log_valid pred nl lb) as ValidB.
  { eapply valid_sublog; [|exact ValidA]. intros v H; specialize (Keep lb v H); rewrite A in Keep; exact Keep. }
  exists rb,lb,la; split; [reflexivity|]. split; [exact A|]. split; [exact ValidB|]. split; [exact ValidA|]. split; assumption.
Qed.
