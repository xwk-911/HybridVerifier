From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume Consolidate
  PredicatePrecision ConsumeSplit ConsumeFrame PreciseConsumeFrame.
Import ListNotations.
Set Implicit Arguments.

Definition spine_goal pred f rho w := holds_in (spine_meaning pred rho f) w.
Definition consume_spine_cps pred cert check s f log (Q : continuation) :=
  let '(s',log') := addcheck s 0 (spine_goal pred f) log in
  let s0 := consolidate s' in
  match consume_split pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) f log' with
  | Consumed out => Q (finish_consume out) (consume_log out)
  | ConsumeFailed failed => (false,failed) end.

Theorem consume_spine_cps_keeps_log pred cert check s f log Q :
  preserves_log Q -> forall v, In v log -> In v (snd (consume_spine_cps pred cert check s f log Q)).
Proof.
  intros Keep v Hin; unfold consume_spine_cps; cbn.
  pose proof (@consume_split_keeps_log f pred cert check
    (consolidate (State (freeze s) (HVC 0 (freeze s) (spine_goal pred f)::vcs s)))
    (h (freeze s)) (hopt (freeze s)) (HVC 0 (freeze s) (spine_goal pred f)::log) v (or_intror Hin)) as Kept.
  destruct (consume_split pred cert check
    (consolidate (State (freeze s) (HVC 0 (freeze s) (spine_goal pred f)::vcs s)))
    (h (freeze s)) (hopt (freeze s)) f (HVC 0 (freeze s) (spine_goal pred f)::log)) as [out|failed];
    cbn in *; auto.
Qed.

Theorem consume_spine_hybrid_sound pred nl rho cert check s w f log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> isHybrid (freeze s) = true -> preserves_log Q ->
  consume_spine_cps pred cert check s f log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log,
    subperm pc (wperm w) /\ spine_meaning pred rho f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Cert Model Wf Mode Keep Run Valid.
  unfold consume_spine_cps in Run; cbn in Run.
  set (s0 := consolidate (fst (addcheck s 0 (spine_goal pred f) log))) in *.
  set (log0 := snd (addcheck s 0 (spine_goal pred f) log)) in *.
  change (match consume_split pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) f log0 with
    Consumed out => Q (finish_consume out) (consume_log out)
    | ConsumeFailed failed => (false,failed) end = (true,final)) in Run.
  destruct (consume_split pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) f log0) as [answer|failed] eqn:Step;
    [|discriminate].
  assert (log_valid pred nl (consume_log answer)) as LocalValid.
  { eapply valid_sublog; [|exact Valid]. intros v H.
    specialize (Keep (finish_consume answer) (consume_log answer) v H); rewrite Run in Keep; exact Keep. }
  assert (log_valid pred nl log0) as InitialValid.
  { eapply valid_sublog; [|exact LocalValid]. intros v H.
    pose proof (@consume_split_keeps_log f pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) log0 v H) as Kept.
    rewrite Step in Kept; exact Kept. }
  destruct (@addcheck_log_requires_frozen_goal pred nl s 0 (spine_goal pred f) log InitialValid rho w Model)
    as [pc [Sub Target]].
  assert (models pred nl rho s0 w) as M0 by (apply consolidate_sound; exact Model).
  pose proof M0 as [HH [HO _]].
  assert (resources_hold pred rho (h (freeze s0)) (hopt (freeze s0)) (wmem w) (wperm w)) as Resources.
  { split; [exact HH|exact HO]. }
  destruct (@consume_split_hybrid_frame f pred nl rho cert check s0 (h (freeze s0)) (hopt (freeze s0))
    w (wperm w) pc log0 answer Sound Cert M0 Mode (proj1 Wf) Resources Target Step LocalValid) as [Frame Only].
  pose proof (@consume_split_evaluation_state_sound f pred nl rho cert check s0 (h (freeze s0)) (hopt (freeze s0))
    w log0 answer M0 Step LocalValid) as [_ [_ [Env [Path NL]]]].
  exists pc,(finish_consume answer),(consume_log answer); split; [exact Sub|]. split; [exact Target|].
  split.
  - destruct Frame as [H O]; split; [exact H|]. split; [exact O|]. split; assumption.
  - split; assumption.
Qed.

Theorem consume_spine_sound pred nl rho cert check s w f log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_spine_cps pred cert check s f log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log,
    subperm pc (wperm w) /\ spine_meaning pred rho f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    Q out local_log = (true,final) /\ log_valid pred nl local_log.
Proof.
  intros Sound Cert Model Wf Keep Run Valid.
  destruct (isHybrid (freeze s)) eqn:Mode.
  - eapply consume_spine_hybrid_sound; eauto.
  - unfold consume_spine_cps in Run; cbn in Run.
    set (s0 := consolidate (fst (addcheck s 0 (spine_goal pred f) log))) in *.
    set (log0 := snd (addcheck s 0 (spine_goal pred f) log)) in *.
    change (match consume_split pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) f log0 with
      Consumed out => Q (finish_consume out) (consume_log out)
      | ConsumeFailed failed => (false,failed) end = (true,final)) in Run.
    assert (hopt (freeze s0) = []) as Empty by (apply (proj2 Wf); exact Mode).
    rewrite Empty in Run.
    destruct (consume_split pred cert check s0 (h (freeze s0)) [] f log0) as [answer|failed] eqn:Step;
      [|discriminate].
    assert (log_valid pred nl (consume_log answer)) as LocalValid.
    { eapply valid_sublog; [|exact Valid]. intros v H.
      specialize (Keep (finish_consume answer) (consume_log answer) v H); rewrite Run in Keep; exact Keep. }
    assert (models pred nl rho s0 w) as M0 by (apply consolidate_sound; exact Model).
    pose proof M0 as [HH [HO _]].
    assert (resources_hold pred rho (h (freeze s0)) [] (wmem w) (wperm w)) as Resources.
    { split; [exact HH|constructor]. }
    destruct (@consume_split_precise_frame f pred nl rho cert check s0 (h (freeze s0)) w (wperm w)
      log0 answer Sound M0 Mode Resources Step LocalValid) as [pc [Sub [Target [Frame Opt]]]].
    pose proof (@consume_split_evaluation_state_sound f pred nl rho cert check s0 (h (freeze s0)) []
      w log0 answer M0 Step LocalValid) as [_ [_ [Env [Path NL]]]].
    exists pc,(finish_consume answer),(consume_log answer); split; [exact Sub|]. split; [exact Target|].
    split.
    + unfold finish_consume,symbolic_models,with_heaps; cbn; rewrite Opt.
      destruct Frame as [H O]; split; [exact H|]. split; [exact O|]. split; assumption.
    + split; assumption.
Qed.
