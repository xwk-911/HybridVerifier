From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval PredicateConsume
  PredicatePrecision ConsumeSplit ConsumeFrame PreciseConsumeFrame Consolidate.
Import ListNotations.
Set Implicit Arguments.

(* Guards and atom arguments are symbolic terms at this layer. The original
   evaluation snapshot and residual heaps stay separate throughout CPS. *)
Inductive control_formula := FSpine (f : consume_spine)
  | FSequence (a b : control_formula) | FConditional (guard : term) (yes no : control_formula).
Fixpoint control_meaning pred rho f : SL := match f with
  | FSpine a => spine_meaning pred rho a
  | FSequence a b => sep (control_meaning pred rho a) (control_meaning pred rho b)
  | FConditional t a b => if Nat.eqb (denote rho t) 0 then control_meaning pred rho b else control_meaning pred rho a end.
Definition consume_cont := consume_answer -> bool * list hybrid_vc.
Definition consume_cont_keeps (K : consume_cont) := forall out v,
  In v (consume_log out) -> In v (snd (K out)).
Fixpoint consume_control pred cert check s hs os f log (K : consume_cont) := match f with
  | FSpine a => match consume_split pred cert check s hs os a log with
      Consumed out => K out | ConsumeFailed failed => (false,failed) end
  | FSequence a b => consume_control pred cert check s hs os a log
      (fun out => consume_control pred cert check (eval_state out) (remaining_h out) (remaining_opt out) b (consume_log out) K)
  | FConditional t yes no => BranchCPS.branch check s (truthy t)
      (fun st lt => consume_control pred cert check st hs os yes lt K)
      (fun sf lf => consume_control pred cert check sf hs os no lf K) log end.
Theorem consume_control_keeps f : forall pred cert check s hs os log K,
  consume_cont_keeps K -> forall v, In v log -> In v (snd (consume_control pred cert check s hs os f log K)).
Proof.
  induction f as [a|a IHa b IHb|t a IHa b IHb]; intros pred cert check s hs os log K Keep v Hin; cbn.
  - pose proof (@consume_split_keeps_log a pred cert check s hs os log v Hin) as Kept.
    destruct (consume_split pred cert check s hs os a log); cbn in *; auto.
  - apply IHa; [|exact Hin]. intros out u Hu. apply IHb; auto.
  - apply branch_keeps_log; auto; intros st lt u Hu; [apply IHa|apply IHb]; auto.
Qed.
Definition control_result pred nl rho w owned pc mode (K : consume_cont) := exists out final,
  models pred nl rho (eval_state out) w /\ isHybrid (freeze (eval_state out)) = mode /\
  heap_wf (freeze (finish_consume out)) /\
  resources_hold pred rho (remaining_h out) (remaining_opt out) (wmem w) (subtract_perm owned pc) /\
  K out = (true,final) /\ log_valid pred nl final.
Lemma control_pack pred nl rho w owned pc mode K out final :
  models pred nl rho (eval_state out) w -> isHybrid (freeze (eval_state out)) = mode ->
  heap_wf (freeze (finish_consume out)) ->
  resources_hold pred rho (remaining_h out) (remaining_opt out) (wmem w) (subtract_perm owned pc) ->
  K out = (true,final) -> log_valid pred nl final -> control_result pred nl rho w owned pc mode K.
Proof. intros; exists out,final; tauto. Qed.

Theorem consume_control_hybrid_sound f : forall pred nl rho cert check s hs os w owned pc log K final,
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  isHybrid (freeze s) = true -> storage_only os -> resources_hold pred rho hs os (wmem w) owned ->
  control_meaning pred rho f (wmem w) pc -> consume_cont_keeps K ->
  consume_control pred cert check s hs os f log K = (true,final) -> log_valid pred nl final ->
  control_result pred nl rho w owned pc true K.
Proof.
  induction f as [a|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs os w owned pc log K final Sound Cert Model Mode Only Resources Target Keep Run Valid;
    cbn in Run,Target.
  - destruct (consume_split pred cert check s hs os a log) as [out|failed] eqn:E; [|discriminate].
    assert (log_valid pred nl (consume_log out)) as Vo.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize (Keep out v H); rewrite Run in Keep; exact Keep. }
    pose proof (@consume_split_evaluation_state_sound a pred nl rho cert check s hs os w log out Model E Vo) as Mout.
    pose proof (@consume_split_mode a pred cert check s hs os log out E) as ModeOut.
    rewrite Mode in ModeOut.
    pose proof (@consume_split_heap_wf a pred cert check s hs os log out Only
      ltac:(rewrite Mode; discriminate) E) as Wf.
    destruct (@consume_split_hybrid_frame a pred nl rho cert check s hs os w owned pc log out
      Sound Cert Model Mode Only Resources Target E Vo) as [Frame _].
    eapply control_pack; eauto.
  - destruct Target as [pa [pb [D [J [Ta Tb]]]]].
    assert (consume_cont_keeps (fun out => consume_control pred cert check (eval_state out)
      (remaining_h out) (remaining_opt out) b (consume_log out) K)) as Ka.
    { intros out v H; apply consume_control_keeps; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Model Mode Only Resources Ta Ka Run Valid)
      as [first [midlog [Ma [Modea [Wfa [Ra [Runb Vb]]]]]]].
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Ma Modea (proj1 Wfa) Ra Tb Keep Runb Vb)
      as [out [endlog [Mout [Modeout [Wfout [Rb [End Vend]]]]]]].
    eapply (@control_pack pred nl rho w owned pc true K out endlog); try eassumption.
    eapply resources_remove_join; eauto.
  - destruct (Nat.eqb (denote rho t) 0) eqn:Zero.
    + assert (~prop_meaning (truthy t) rho) as FalseGuard.
      { apply Nat.eqb_eq in Zero; cbn; tauto. }
      destruct (@branch_false_sound pred nl rho s w check (truthy t)
        (fun st lt => consume_control pred cert check st hs os a lt K)
        (fun sf lf => consume_control pred cert check sf hs os b lf K)
        log final Sound Model FalseGuard Run Valid) as [before [after [R [V M]]]].
      eapply IHb; eauto.
    + assert (prop_meaning (truthy t) rho) as TrueGuard by (apply Nat.eqb_neq in Zero; exact Zero).
      assert (preserves_log (fun sf lf => consume_control pred cert check sf hs os b lf K)) as Fkeep.
      { intros st lt v H; apply consume_control_keeps; auto. }
      destruct (@branch_true_sound pred nl rho s w check (truthy t)
        (fun st lt => consume_control pred cert check st hs os a lt K)
        (fun sf lf => consume_control pred cert check sf hs os b lf K)
        log final Sound Model TrueGuard Fkeep Run Valid) as [after [R [V M]]].
      eapply IHa; eauto.
Qed.

Theorem consume_control_precise_sound f : forall pred nl rho cert check s hs w owned log K final,
  symcheck_sound check -> models pred nl rho s w -> isHybrid (freeze s) = false ->
  resources_hold pred rho hs [] (wmem w) owned -> consume_cont_keeps K ->
  consume_control pred cert check s hs [] f log K = (true,final) -> log_valid pred nl final ->
  exists pc, subperm pc owned /\ control_meaning pred rho f (wmem w) pc /\
    control_result pred nl rho w owned pc false K.
Proof.
  induction f as [a|a IHa b IHb|t a IHa b IHb];
    intros pred nl rho cert check s hs w owned log K final Sound Model Mode Resources Keep Run Valid; cbn in Run.
  - destruct (consume_split pred cert check s hs [] a log) as [out|failed] eqn:E; [|discriminate].
    assert (log_valid pred nl (consume_log out)) as Vo.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize (Keep out v H); rewrite Run in Keep; exact Keep. }
    destruct (@consume_split_precise_frame a pred nl rho cert check s hs w owned log out
      Sound Model Mode Resources E Vo) as [pc [Sub [Target [Frame Opt]]]].
    pose proof (@consume_split_evaluation_state_sound a pred nl rho cert check s hs [] w log out Model E Vo) as Mout.
    pose proof (@consume_split_mode a pred cert check s hs [] log out E) as ModeOut.
    rewrite Mode in ModeOut.
    pose proof (@consume_split_heap_wf a pred cert check s hs [] log out ltac:(constructor) ltac:(auto) E) as Wf.
    exists pc; split; [exact Sub|]. split; [exact Target|].
    eapply (@control_pack pred nl rho w owned pc false K out final); try eassumption.
    rewrite Opt; exact Frame.
  - assert (consume_cont_keeps (fun out => consume_control pred cert check (eval_state out)
      (remaining_h out) (remaining_opt out) b (consume_log out) K)) as Ka.
    { intros out v H; apply consume_control_keeps; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ Sound Model Mode Resources Ka Run Valid)
      as [pa [Suba [Ta [first [midlog [Ma [Modea [Wfa [Ra [Runb Vb]]]]]]]]]].
    assert (remaining_opt first = []) as Oa by (apply (proj2 Wfa); exact Modea).
    rewrite Oa in Runb,Ra.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ Sound Ma Modea Ra Keep Runb Vb)
      as [pb [Subb [Tb [out [endlog [Mout [Modeout [Wfout [Rb [End Vend]]]]]]]]]].
    exists (union_perm pa pb); split.
    + intros x [Ha|Hb]; [apply Suba; exact Ha|exact (proj1 (Subb x Hb))].
    + split.
      * exists pa,pb; split.
        -- intros x Ha Hb; exact (proj2 (Subb x Hb) Ha).
        -- split; [intro x; reflexivity|auto].
      * eapply (@control_pack pred nl rho w owned (union_perm pa pb) false K out endlog); try eassumption.
        eapply (@resources_remove_join pred rho (remaining_h out) (remaining_opt out) (wmem w) owned pa pb (union_perm pa pb));
          [intro x; reflexivity|exact Rb].
  - destruct (Nat.eqb (denote rho t) 0) eqn:Zero.
    + assert (~prop_meaning (truthy t) rho) as FalseGuard by (apply Nat.eqb_eq in Zero; cbn; tauto).
      destruct (@branch_false_sound pred nl rho s w check (truthy t)
        (fun st lt => consume_control pred cert check st hs [] a lt K)
        (fun sf lf => consume_control pred cert check sf hs [] b lf K)
        log final Sound Model FalseGuard Run Valid) as [before [after [R [V M]]]].
      destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ Sound M Mode Resources Keep R V) as [pc [Sub [Target Result]]].
      exists pc; split; [exact Sub|]. split; [cbn; rewrite Zero; exact Target|exact Result].
    + assert (prop_meaning (truthy t) rho) as TrueGuard by (apply Nat.eqb_neq in Zero; exact Zero).
      assert (preserves_log (fun sf lf => consume_control pred cert check sf hs [] b lf K)) as Fkeep.
      { intros st lt v H; apply consume_control_keeps; auto. }
      destruct (@branch_true_sound pred nl rho s w check (truthy t)
        (fun st lt => consume_control pred cert check st hs [] a lt K)
        (fun sf lf => consume_control pred cert check sf hs [] b lf K)
        log final Sound Model TrueGuard Fkeep Run Valid) as [after [R [V M]]].
      destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ Sound M Mode Resources Keep R V) as [pc [Sub [Target Result]]].
      exists pc; split; [exact Sub|]. split; [cbn; rewrite Zero; exact Target|exact Result].
Qed.

Definition control_goal pred f rho w := holds_in (control_meaning pred rho f) w.
Definition consume_control_cps pred cert check s f log (Q : continuation) :=
  let '(s1,log1) := addcheck s 0 (control_goal pred f) log in
  let s2 := consolidate s1 in
  consume_control pred cert check s2 (h (freeze s2)) (hopt (freeze s2)) f log1
    (fun out => Q (finish_consume out) (consume_log out)).

Theorem consume_control_cps_keeps_log pred cert check s f log Q :
  preserves_log Q -> forall v, In v log ->
  In v (snd (consume_control_cps pred cert check s f log Q)).
Proof.
  intros Keep v Hin; unfold consume_control_cps; cbn.
  apply consume_control_keeps; [intros out u Hu; apply Keep; exact Hu|right; exact Hin].
Qed.

(* A branch may append obligations after the concretely selected continuation.
   Its local final log is therefore not identified with the global final log. *)
Theorem consume_control_sound_wf pred nl rho cert check s w f log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_control_cps pred cert check s f log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ control_meaning pred rho f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    heap_wf (freeze out) /\ Q out local_log = (true,after_log) /\
    log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Cert Model Wf Keep Run Valid.
  set (s0 := consolidate (fst (addcheck s 0 (control_goal pred f) log))).
  set (log0 := snd (addcheck s 0 (control_goal pred f) log)).
  set (K := fun out => Q (finish_consume out) (consume_log out)).
  change (consume_control pred cert check s0 (h (freeze s0)) (hopt (freeze s0)) f log0 K
    = (true,final)) in Run.
  assert (consume_cont_keeps K) as Keeps by (intros out v Hv; apply Keep; exact Hv).
  assert (models pred nl rho s0 w) as M0 by (apply consolidate_sound; exact Model).
  assert (resources_hold pred rho (h (freeze s0)) (hopt (freeze s0)) (wmem w) (wperm w)) as Resources.
  { destruct M0 as [H [O _]]; split; assumption. }
  assert (exists pc, subperm pc (wperm w) /\ control_meaning pred rho f (wmem w) pc /\
    control_result pred nl rho w (wperm w) pc (isHybrid (freeze s)) K) as Result.
  { destruct (isHybrid (freeze s)) eqn:Mode.
    - assert (log_valid pred nl log0) as V0.
      { eapply valid_sublog; [|exact Valid]. intros v H.
        pose proof (@consume_control_keeps f pred cert check s0 (h (freeze s0)) (hopt (freeze s0))
          log0 K Keeps v H) as Kept. rewrite Run in Kept; exact Kept. }
      destruct (@addcheck_log_requires_frozen_goal pred nl s 0 (control_goal pred f) log V0 rho w Model)
        as [pc [Sub Target]].
      exists pc; split; [exact Sub|]. split; [exact Target|].
      eapply consume_control_hybrid_sound; eauto; exact (proj1 Wf).
    - assert (hopt (freeze s0) = []) as Empty by (apply (proj2 Wf); exact Mode).
      rewrite Empty in Run,Resources.
      eapply consume_control_precise_sound; eauto. }
  destruct Result as [pc [Sub [Target [answer [after_log [Ma [Mode [Wfa [Frame [End Va]]]]]]]]]].
  assert (log_valid pred nl (consume_log answer)) as Vl.
  { eapply valid_sublog; [|exact Va]. intros v H.
    specialize (Keeps answer v H); rewrite End in Keeps; exact Keeps. }
  exists pc,(finish_consume answer),(consume_log answer),after_log.
  split; [exact Sub|]. split; [exact Target|]. split.
  - destruct Frame as [H O]; destruct Ma as [_ [_ [Env [Path NL]]]].
    split; [exact H|]. split; [exact O|]. split; assumption.
  - split; [exact Wfa|]. split; [exact End|auto].
Qed.

Theorem consume_control_sound pred nl rho cert check s w f log Q final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  heap_wf (freeze s) -> preserves_log Q ->
  consume_control_cps pred cert check s f log Q = (true,final) -> log_valid pred nl final ->
  exists pc out local_log after_log,
    subperm pc (wperm w) /\ control_meaning pred rho f (wmem w) pc /\
    symbolic_models pred rho (freeze out) (transfer w pc) /\
    Q out local_log = (true,after_log) /\
    log_valid pred nl local_log /\ log_valid pred nl after_log.
Proof.
  intros Sound Policy Model Wf Keep Run Valid.
  destruct (@consume_control_sound_wf pred nl rho cert check s w f log Q final
    Sound Policy Model Wf Keep Run Valid) as [pc [out [local_log [after_log H]]]].
  exists pc,out,local_log,after_log; tauto.
Qed.
