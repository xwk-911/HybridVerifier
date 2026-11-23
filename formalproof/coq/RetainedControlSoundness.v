From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS ConditionalEval PredicateConsume
  PredicatePrecision ConsumeSplit ConsumeFrame PreciseConsumeFrame Consolidate ConditionalConsume RetainedHeap ConsumeRetention.
Import ListNotations.
Set Implicit Arguments.

Definition retained_control_result (hs os:list resource) pred nl rho w owned pc mode (K : consume_cont) := exists out final,
  models pred nl rho (eval_state out) w /\ isHybrid (freeze (eval_state out)) = mode /\
  heap_wf (freeze (finish_consume out)) /\
  resources_hold pred rho (remaining_h out) (remaining_opt out) (wmem w) (subtract_perm owned pc) /\
  retained_resources(remaining_h out)hs /\ retained_resources(remaining_opt out)os /\ K out = (true,final) /\ log_valid pred nl final.
Lemma retained_control_pack hs os pred nl rho w owned pc mode K out final :
  models pred nl rho (eval_state out) w -> isHybrid (freeze (eval_state out)) = mode ->
  heap_wf (freeze (finish_consume out)) ->
  resources_hold pred rho (remaining_h out) (remaining_opt out) (wmem w) (subtract_perm owned pc) ->
  retained_resources(remaining_h out)hs -> retained_resources(remaining_opt out)os -> K out = (true,final) -> log_valid pred nl final -> retained_control_result hs os pred nl rho w owned pc mode K.
Proof. intros; exists out,final; tauto. Qed.

Theorem consume_control_hybrid_retained f : forall pred nl rho cert check s hs os w owned pc log K final,
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w ->
  isHybrid (freeze s) = true -> storage_only os -> resources_hold pred rho hs os (wmem w) owned ->
  control_meaning pred rho f (wmem w) pc -> consume_cont_keeps K ->
  consume_control pred cert check s hs os f log K = (true,final) -> log_valid pred nl final ->
  retained_control_result hs os pred nl rho w owned pc true K.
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
    eapply retained_control_pack; eauto using consume_split_retention,consume_split_cache_retention.
  - destruct Target as [pa [pb [D [J [Ta Tb]]]]].
    assert (consume_cont_keeps (fun out => consume_control pred cert check (eval_state out)
      (remaining_h out) (remaining_opt out) b (consume_log out) K)) as Ka.
    { intros out v H; apply consume_control_keeps; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Model Mode Only Resources Ta Ka Run Valid)
      as [first [midlog [Ma [Modea [Wfa [Ra [Reta [Cacha [Runb Vb]]]]]]]]].
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sound Cert Ma Modea (proj1 Wfa) Ra Tb Keep Runb Vb)
      as [out [endlog [Mout [Modeout [Wfout [Rb [Retb [Cachb [End Vend]]]]]]]]].
    eapply (@retained_control_pack hs os pred nl rho w owned pc true K out endlog); try eassumption.
    + eapply resources_remove_join; eauto.
    + eapply retained_trans; eassumption.
    + eapply retained_trans; eassumption.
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

Theorem consume_control_precise_retained f : forall pred nl rho cert check s hs w owned log K final,
  symcheck_sound check -> models pred nl rho s w -> isHybrid (freeze s) = false ->
  resources_hold pred rho hs [] (wmem w) owned -> consume_cont_keeps K ->
  consume_control pred cert check s hs [] f log K = (true,final) -> log_valid pred nl final ->
  exists pc, subperm pc owned /\ control_meaning pred rho f (wmem w) pc /\
    retained_control_result hs [] pred nl rho w owned pc false K.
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
    eapply (@retained_control_pack hs [] pred nl rho w owned pc false K out final); try eassumption.
    + rewrite Opt; exact Frame.
    + eapply consume_split_retention; exact E.
    + eapply consume_split_cache_retention; exact E.
  - assert (consume_cont_keeps (fun out => consume_control pred cert check (eval_state out)
      (remaining_h out) (remaining_opt out) b (consume_log out) K)) as Ka.
    { intros out v H; apply consume_control_keeps; auto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ _ Sound Model Mode Resources Ka Run Valid)
      as [pa [Suba [Ta [first [midlog [Ma [Modea [Wfa [Ra [Reta [Cacha [Runb Vb]]]]]]]]]]]].
    assert (remaining_opt first = []) as Oa by (apply (proj2 Wfa); exact Modea).
    rewrite Oa in Runb,Ra.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ _ Sound Ma Modea Ra Keep Runb Vb)
      as [pb [Subb [Tb [out [endlog [Mout [Modeout [Wfout [Rb [Retb [Cachb [End Vend]]]]]]]]]]]].
    exists (union_perm pa pb); split.
    + intros x [Ha|Hb]; [apply Suba; exact Ha|exact (proj1 (Subb x Hb))].
    + split.
      * exists pa,pb; split.
        -- intros x Ha Hb; exact (proj2 (Subb x Hb) Ha).
        -- split; [intro x; reflexivity|auto].
      * eapply (@retained_control_pack hs [] pred nl rho w owned (union_perm pa pb) false K out endlog); try eassumption.
        -- eapply (@resources_remove_join pred rho (remaining_h out) (remaining_opt out) (wmem w) owned pa pb (union_perm pa pb));
          [intro x; reflexivity|exact Rb].
        -- eapply retained_trans; eassumption.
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

