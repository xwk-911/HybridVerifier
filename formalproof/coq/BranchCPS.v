From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS.
Import ListNotations.
Set Implicit Arguments.

Definition assume s P := with_pi s (P :: pi (freeze s)).
Lemma assume_models pred nl rho s w P :
  models pred nl rho (assume s P) w <-> models pred nl rho s w /\ prop_meaning P rho.
Proof.
  destruct s as [[b ns hs os gs ps] vs]; unfold models, snapshot_models, assume, with_pi; simpl.
  rewrite Forall_cons_iff; tauto.
Qed.
Definition continuation := state -> list hybrid_vc -> bool * list hybrid_vc.
Definition preserves_log (Q : continuation) := forall s log v,
  In v log -> In v (snd (Q s log)).
Definition combine s P rt rf log :=
  if isHybrid (freeze s) then
    if xorb rt rf then
      (orb rt rf, snd (addcheck s 0 (fun rho _ => if rt then prop_meaning P rho else ~prop_meaning P rho) log))
    else (orb rt rf,log)
  else (andb rt rf,log).
Definition branch (check : symcheck) s P (Qt Qf : continuation) log :=
  let skipped := negb (isHybrid (freeze s)) in
  let '(rt,lt) := if check (pi (freeze s)) (sprop_not P)
    then (skipped,log) else Qt (assume s P) log in
  let '(rf,lf) := if check (pi (freeze s)) P
    then (skipped,lt) else Qf (assume s (sprop_not P)) lt in
  combine s P rt rf lf.

Lemma combine_keeps_log s P rt rf log v : In v log -> In v (snd (combine s P rt rf log)).
Proof. unfold combine; destruct (isHybrid (freeze s)), rt, rf; simpl; auto. Qed.
Lemma valid_sublog pred nl xs ys : (forall v, In v xs -> In v ys) ->
  log_valid pred nl ys -> log_valid pred nl xs.
Proof. unfold log_valid; rewrite !Forall_forall; intros Sub V v H; apply V,Sub,H. Qed.
Theorem combine_sound pred nl rho s w P rt rf log final :
  models pred nl rho s w -> combine s P rt rf log = (true,final) -> log_valid pred nl final ->
  (prop_meaning P rho -> rt = true) /\ (~prop_meaning P rho -> rf = true).
Proof.
  intros Model E Valid; unfold combine in E.
  destruct (isHybrid (freeze s)) eqn:Hybrid.
  - destruct rt,rf; simpl in E; inversion E; subst; try (split; auto; fail).
    + assert (prop_meaning P rho) as Ptrue.
      { exact (@addcheck_log_requires_frozen_goal pred nl s 0
          (fun rho _ => prop_meaning P rho) log Valid rho w Model). }
      split; auto; contradiction.
    + assert (~prop_meaning P rho) as Pfalse.
      { exact (@addcheck_log_requires_frozen_goal pred nl s 0
          (fun rho _ => ~prop_meaning P rho) log Valid rho w Model). }
      split; auto; contradiction.
  - destruct rt,rf; simpl in E; inversion E; subst; split; auto.
Qed.
Theorem branch_keeps_log check s P Qt Qf log :
  preserves_log Qt -> preserves_log Qf -> forall v, In v log -> In v (snd (branch check s P Qt Qf log)).
Proof.
  intros T F v H; unfold branch.
  destruct (check (pi (freeze s)) (sprop_not P)) eqn:Ct.
  - destruct (check (pi (freeze s)) P) eqn:Cf.
    + apply combine_keeps_log; auto.
    + destruct (Qf (assume s (sprop_not P)) log) as [rf lf] eqn:Qfalse.
      apply combine_keeps_log. specialize (F (assume s (sprop_not P)) log v H).
      rewrite Qfalse in F; exact F.
  - destruct (Qt (assume s P) log) as [rt lt] eqn:Qtrue.
    assert (In v lt) as Ht by (specialize (T (assume s P) log v H); rewrite Qtrue in T; exact T).
    destruct (check (pi (freeze s)) P) eqn:Cf.
    + apply combine_keeps_log; exact Ht.
    + destruct (Qf (assume s (sprop_not P)) lt) as [rf lf] eqn:Qfalse.
      apply combine_keeps_log. specialize (F (assume s (sprop_not P)) lt v Ht).
      rewrite Qfalse in F; exact F.
Qed.

Theorem branch_true_sound pred nl rho s w check P Qt Qf log final :
  symcheck_sound check -> models pred nl rho s w -> prop_meaning P rho ->
  preserves_log Qf -> branch check s P Qt Qf log = (true,final) -> log_valid pred nl final ->
  exists lt, Qt (assume s P) log = (true,lt) /\
    log_valid pred nl lt /\ models pred nl rho (assume s P) w.
Proof.
  intros Sound Model Ptrue F E Valid.
  assert (check (pi (freeze s)) (sprop_not P) = false) as Feasible.
  { destruct (check (pi (freeze s)) (sprop_not P)) eqn:C; [|reflexivity].
    destruct Model as [_ [_ [_ [Path _]]]].
    pose proof (Sound _ _ C rho Path) as Contra; simpl in Contra; contradiction. }
  unfold branch in E; rewrite Feasible in E.
  destruct (Qt (assume s P) log) as [rt lt] eqn:Qtrue.
  assert (exists rf lf,
    (if check (pi (freeze s)) P then (negb (isHybrid (freeze s)),lt)
      else Qf (assume s (sprop_not P)) lt) = (rf,lf) /\
    (forall v, In v lt -> In v lf)) as Tail.
  { destruct (check (pi (freeze s)) P).
    - eexists; eexists; split; [reflexivity|auto].
    - destruct (Qf (assume s (sprop_not P)) lt) as [rf lf] eqn:Qfalse.
      exists rf,lf; split; [reflexivity|]. intros v Hin.
      specialize (F (assume s (sprop_not P)) lt v Hin); rewrite Qfalse in F; exact F. }
  destruct Tail as [rf [lf [Tail Sub]]]; rewrite Tail in E.
  destruct (@combine_sound pred nl rho s w P rt rf lf final Model E Valid) as [T _].
  specialize (T Ptrue); subst rt.
  exists lt; split; [reflexivity|]. split.
  - eapply valid_sublog; [|exact Valid]. intros v Hin.
    assert (In v (snd (combine s P true rf lf))) by (apply combine_keeps_log,Sub,Hin).
    rewrite E in H; exact H.
  - apply assume_models; auto.
Qed.

Theorem branch_false_sound pred nl rho s w check P Qt Qf log final :
  symcheck_sound check -> models pred nl rho s w -> ~prop_meaning P rho ->
  branch check s P Qt Qf log = (true,final) -> log_valid pred nl final ->
  exists lt lf, Qf (assume s (sprop_not P)) lt = (true,lf) /\
    log_valid pred nl lf /\ models pred nl rho (assume s (sprop_not P)) w.
Proof.
  intros Sound Model Pfalse E Valid.
  assert (check (pi (freeze s)) P = false) as Feasible.
  { destruct (check (pi (freeze s)) P) eqn:C; [|reflexivity].
    destruct Model as [_ [_ [_ [Path _]]]].
    pose proof (Sound _ _ C rho Path) as Contra; contradiction. }
  unfold branch in E; rewrite Feasible in E.
  destruct (if check (pi (freeze s)) (sprop_not P) then (negb (isHybrid (freeze s)),log)
    else Qt (assume s P) log) as [rt lt] eqn:Qtrue.
  destruct (Qf (assume s (sprop_not P)) lt) as [rf lf] eqn:Qfalse.
  destruct (@combine_sound pred nl rho s w P rt rf lf final Model E Valid) as [_ F].
  specialize (F Pfalse); subst rf.
  exists lt,lf; split; [exact Qfalse|]. split.
  - eapply valid_sublog; [|exact Valid]. intros v Hin.
    assert (In v (snd (combine s P rt true lf))) by (apply combine_keeps_log; exact Hin).
    rewrite E in H; exact H.
  - apply assume_models; auto.
Qed.
