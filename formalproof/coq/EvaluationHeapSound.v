From HybridQCP Require Import QuantifiedSupport ProductionBinders.
From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions EvalTrace BranchCPS ConditionalEval
 PredicateConsume HeapWellFormed EvalWellFormed AssignmentCPS.
From HybridQCP Require Import EvaluationOrdinaryHeap.
Import ListNotations.
Set Implicit Arguments.
Definition heap_source_result pred nl rho w n e s (K : kont) :=
  exists rho' out final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\
    cevaluates rho w e (denote rho' (output_value out)) /\
    K out = (true,final) /\ log_valid pred nl final /\ h(freeze(output_state out))=h(freeze s).

Lemma pack_heap_result pred nl rho rho' w n e K out final s :
  h(freeze(output_state out))=h(freeze s) ->
  agrees_below n rho rho' -> n <= next_symbol out ->
  bounded_state (next_symbol out) (output_state out) ->
  below (next_symbol out) (term_vars (output_value out)) ->
  models pred nl rho' (output_state out) w -> cevaluates rho w e (denote rho' (output_value out)) ->
  K out = (true,final) -> log_valid pred nl final -> heap_source_result pred nl rho w n e s K.
Proof. intros Shape A B C D E F G H; exists rho',out,final; tauto. Qed.
Theorem ceval_sound_same_heap e : forall pred nl rho mode check s w n log K final,
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n (cexpr_vars e) ->
  (mode = Producing -> exists v, cevaluates rho w e v) -> kont_keeps_log K ->
  ceval mode check s e n log K = (true,final) -> log_valid pred nl final ->
  heap_source_result pred nl rho w n e s K.
Proof.
  induction e as [a|g IHg y IHy f IHf|op a IH|op a IHa b IHb|a IH T];
    intros pred nl rho mode check s w n log K final Sound Model Bs Be Frame Keep Run Valid; simpl in Run,Be.
  - destruct (eval_attempt mode check s a n log) as [out|failed] eqn:E; [|discriminate].
    pose proof (@eval_attempt_success a mode check s n log out E) as Step.
    assert (log_valid pred nl (output_log out)) as Vout.
    { eapply valid_sublog; [|exact Valid]. intros v H; specialize (Keep out v H); rewrite Run in Keep; exact Keep. }
    assert (mode = Producing -> exists v, evaluates rho w a v) as Fr.
    { intros Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (@eval_sound a pred nl rho mode check s w n log out Sound Model Bs Be Fr Step Vout)
      as [rho' [Agree [M Eval]]].
    destruct (@eval_bounded a mode check s n log out Bs Be Step) as [Le [Bstate Bvalue]].
    eapply (@pack_heap_result pred nl rho rho' w n _ K out final s); try (eapply eval_step_ordinary_heap; exact Step); eauto. constructor; exact Eval.
  - apply below_app in Be as [Bg Byf]; apply below_app in Byf as [By Bf].
    set (G := fun out : answer => BranchCPS.branch check (output_state out) (truthy (output_value out))
      (fun st lt => ceval mode check st y (next_symbol out) lt K)
      (fun sf lf => ceval mode check sf f (next_symbol out) lf K) (output_log out)) in *.
    assert (kont_keeps_log G) as Gkeep.
    { intros out v H; unfold G; apply branch_keeps_log; auto;
        intros st lt u Hu; apply ceval_keeps_log; auto. }
    assert (mode = Producing -> exists v, cevaluates rho w g v) as Fg.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IHg _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Bg Fg Gkeep Run Valid)
      as [rho1 [out [guardlog [A1 [Le [Bstate [Bt [M1 [Evalg [GuardRun [GuardValid HeapGuard]]]]]]]]]]].
    assert (agree_on (cexpr_vars y) rho rho1) as Ay by (eapply cexpr_below_agree; eauto).
    assert (agree_on (cexpr_vars f) rho rho1) as Af by (eapply cexpr_below_agree; eauto).
    unfold G in GuardRun.
    destruct (Nat.eq_dec (denote rho1 (output_value out)) 0) as [Zero|Nonzero].
    + assert (~prop_meaning (truthy (output_value out)) rho1) as FalseGuard by (simpl; tauto).
      destruct (@branch_false_sound pred nl rho1 (output_state out) w check (truthy (output_value out))
        (fun st lt => ceval mode check st y (next_symbol out) lt K)
        (fun sf lf => ceval mode check sf f (next_symbol out) lf K)
        (output_log out) guardlog Sound M1 FalseGuard GuardRun GuardValid)
        as [before [after [FalseRun [FalseValid FalseModel]]]].
      assert (bounded_state (next_symbol out) (assume (output_state out) (sprop_not (truthy (output_value out))))) as Bfalse.
      { apply assume_bounded; auto. apply truthy_bounded; exact Bt. }
      assert (below (next_symbol out) (cexpr_vars f)) as Bf' by (eapply below_mono; eauto).
      assert (mode = Producing -> exists v, cevaluates rho1 w f v) as Ff.
      { intro Mode; rewrite Zero in Evalg.
        destruct (@if_false_framed rho w g y f (Frame Mode) Evalg) as [v E].
        exists v; eapply cevaluates_agree; eauto. }
      destruct (IHf _ _ _ _ _ _ _ _ _ _ _ Sound FalseModel Bfalse Bf' Ff Keep FalseRun FalseValid)
        as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evalf [EndRun [EndValid HeapEnd]]]]]]]]]]].
      assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
      eapply (@pack_heap_result pred nl rho rho2 w n _ K out2 endlog s); try (cbn in HeapEnd; congruence); try eassumption; [lia|].
      eapply CE_if_false; [rewrite <- Zero; exact Evalg|].
      eapply cevaluates_agree; [|exact Evalf]. intros z Hin; symmetry; apply Af; exact Hin.
    + assert (prop_meaning (truthy (output_value out)) rho1) as TrueGuard by exact Nonzero.
      assert (preserves_log (fun sf lf => ceval mode check sf f (next_symbol out) lf K)) as Fkeep.
      { intros st lt v H; apply ceval_keeps_log; auto. }
      destruct (@branch_true_sound pred nl rho1 (output_state out) w check (truthy (output_value out))
        (fun st lt => ceval mode check st y (next_symbol out) lt K)
        (fun sf lf => ceval mode check sf f (next_symbol out) lf K)
        (output_log out) guardlog Sound M1 TrueGuard Fkeep GuardRun GuardValid)
        as [after [TrueRun [TrueValid TrueModel]]].
      assert (bounded_state (next_symbol out) (assume (output_state out) (truthy (output_value out)))) as Btrue.
      { apply assume_bounded; auto. apply truthy_bounded; exact Bt. }
      assert (below (next_symbol out) (cexpr_vars y)) as By' by (eapply below_mono; eauto).
      assert (mode = Producing -> exists v, cevaluates rho1 w y v) as Fy.
      { intro Mode; destruct (@if_true_framed rho w g y f _ (Frame Mode) Evalg Nonzero) as [v E].
        exists v; eapply cevaluates_agree; eauto. }
      destruct (IHy _ _ _ _ _ _ _ _ _ _ _ Sound TrueModel Btrue By' Fy Keep TrueRun TrueValid)
        as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evaly [EndRun [EndValid HeapEnd]]]]]]]]]]].
      assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
      eapply (@pack_heap_result pred nl rho rho2 w n _ K out2 endlog s); try (cbn in HeapEnd; congruence); try eassumption; [lia|].
      eapply CE_if_true; [exact Evalg|exact Nonzero|].
      eapply cevaluates_agree; [|exact Evaly]. intros z Hin; symmetry; apply Ay; exact Hin.
  - set (Ku := fun out => K (return_unary op out)) in *.
    assert (kont_keeps_log Ku) as Kkeep by (intros out v H; apply Keep; exact H).
    assert (mode = Producing -> exists v, cevaluates rho w a v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be Fa Kkeep Run Valid)
      as [rho1 [out [endlog [A [Le [Bstate [Bt [M [Eval [EndRun [EndValid HeapEnd]]]]]]]]]]].
    eapply (@pack_heap_result pred nl rho rho1 w n _ K (return_unary op out) endlog s); try exact HeapEnd; try eassumption.
    simpl; constructor; exact Eval.
  - apply below_app in Be as [Ba Bb].
    set (Ka := fun out => ceval mode check (output_state out) b (next_symbol out) (output_log out)
      (fun out' => K (return_binary op out out'))) in *.
    assert (kont_keeps_log Ka) as Kkeep.
    { intros out v H; apply ceval_keeps_log; auto. intros out' u Hu; apply Keep; exact Hu. }
    assert (mode = Producing -> exists v, cevaluates rho w a v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Ba Fa Kkeep Run Valid)
      as [rho1 [out1 [log1 [A1 [Le1 [B1 [Bt1 [M1 [Evala [Runb [Validb HeapLeft]]]]]]]]]]].
    assert (below (next_symbol out1) (cexpr_vars b)) as Bb' by (eapply below_mono; eauto).
    assert (agree_on (cexpr_vars b) rho rho1) as Ab by (exact (@cexpr_below_agree n rho rho1 b Bb A1)).
    assert (mode = Producing -> exists v, cevaluates rho1 w b v) as Fb.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst.
      eexists; eapply cevaluates_agree; [exact Ab|eauto]. }
    assert (kont_keeps_log (fun out => K (return_binary op out1 out))) as Bkeep
      by (intros out v H; apply Keep; exact H).
    unfold Ka in Runb.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Sound M1 B1 Bb' Fb Bkeep Runb Validb)
      as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evalb [EndRun [EndValid HeapEnd]]]]]]]]]]].
    assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
    assert (below (next_symbol out2) (term_vars (output_value (return_binary op out1 out2)))) as Bout.
    { simpl; apply below_app; split; auto; eapply below_mono; eauto. }
    eapply (@pack_heap_result pred nl rho rho2 w n _ K (return_binary op out1 out2) endlog s); try (cbn; congruence);
      try eassumption; [simpl; lia|].
    simpl; rewrite (@term_below_agree (next_symbol out1) rho1 rho2 (output_value out1) Bt1 A2).
    constructor; [exact Evala|]. eapply cevaluates_agree; [|exact Evalb].
    intros z Hin; symmetry; apply Ab; exact Hin.
  - set (Kr := fun out => match read_attempt mode check (output_state out) (output_value out) T
        (next_symbol out) (output_log out) with Done a => K a | Failed failed_log => (false,failed_log) end) in *.
    assert (kont_keeps_log Kr) as Kkeep.
    { intros out v H; unfold Kr.
      pose proof (@read_attempt_keeps_log mode check (output_state out) (output_value out) T
        (next_symbol out) (output_log out) v H) as Kept.
      destruct (read_attempt mode check (output_state out) (output_value out) T (next_symbol out) (output_log out));
        simpl in *; auto. }
    assert (mode = Producing -> exists v, cevaluates rho w a v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be Fa Kkeep Run Valid)
      as [rho1 [out1 [log1 [A1 [Le1 [B1 [Bt1 [M1 [Evala [ReadRun [ReadValid HeapRead]]]]]]]]]]].
    unfold Kr in ReadRun.
    destruct (read_attempt mode check (output_state out1) (output_value out1) T
      (next_symbol out1) (output_log out1)) as [out2|failed_log] eqn:R; [|discriminate].
    pose proof (@read_attempt_success mode check (output_state out1) (output_value out1) T
      (next_symbol out1) (output_log out1) out2 R) as Step.
    assert (log_valid pred nl (output_log out2)) as Vo.
    { eapply valid_sublog; [|exact ReadValid]. intros v H; specialize (Keep out2 v H); rewrite ReadRun in Keep; exact Keep. }
    assert (mode = Producing -> read_access (output_value out1) T rho1 w) as Access.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst.
      match goal with H : cevaluates rho w a ?p |- _ =>
        assert (p = denote rho1 (output_value out1)) by (eapply cevaluates_deterministic; eauto); subst p end.
      unfold read_access; eauto. }
    destruct (@read_answer_sound pred nl rho1 mode check (output_state out1) w (output_value out1) T
      (next_symbol out1) (output_log out1) out2 Sound M1 B1 Bt1 Access Step Vo) as [rho2 [A2 [M2 Cell]]].
    destruct (@read_answer_bounded mode check (output_state out1) (output_value out1) T
      (next_symbol out1) (output_log out1) out2 B1 Bt1 Step) as [Le2 [B2 Bt2]].
    assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
    eapply (@pack_heap_result pred nl rho rho2 w n _ K out2 log1 s); try (rewrite (@read_answer_ordinary_heap mode check (output_state out1) (output_value out1) T (next_symbol out1) (output_log out1) out2 Step); exact HeapRead); try eassumption; [lia|].
    unfold models_cell,addr in Cell; cbn [address contents ctype] in Cell.
    rewrite (@term_below_agree (next_symbol out1) rho1 rho2 (output_value out1) Bt1 A2) in Cell.
    destruct Cell as [Own [Nonzero Value]]. eapply CE_read; eauto.
Qed.

Theorem ceval_sound_same_heap_wf e pred nl rho mode check s w n log K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (cexpr_vars e) ->
  (mode = Producing -> exists v, cevaluates rho w e v) -> kont_keeps_log K ->
  ceval mode check s e n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out local_final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\ heap_wf (freeze (output_state out)) /\
    cevaluates rho w e (denote rho' (output_value out)) /\
    K out = (true,local_final) /\ log_valid pred nl local_final /\h(freeze(output_state out))=h(freeze s).
Proof.
  intros Sound Model Wf Bs Be Frame Keep Run Valid.
  assert (ceval mode check s e n log K = ceval mode check s e n log (well_formed_kont K)) as Eq.
  { apply ceval_only_calls_well_formed; [exact Wf|]. intros out Wo.
    unfold well_formed_kont; apply heap_wfb_spec in Wo; rewrite Wo; reflexivity. }
  rewrite Eq in Run.
  destruct (@ceval_sound_same_heap e pred nl rho mode check s w n log (well_formed_kont K) final
    Sound Model Bs Be Frame (well_formed_kont_keeps Keep) Run Valid)
    as [rho' [out [local_final [Agree [Le [Bstate [Bvalue [M [Eval [Krun [V Heap]]]]]]]]]]].
  unfold well_formed_kont in Krun; destruct (heap_wfb (freeze (output_state out))) eqn:Bound; [|discriminate].
  apply heap_wfb_spec in Bound; exists rho',out,local_final; tauto.
Qed.

Theorem addr_sound_same_heap pred nl rho check s w l n log K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (lvalue_vars l) -> kont_keeps_log K ->
  addr_cps check s l n log K = (true,final) -> log_valid pred nl final ->
  exists rho' out local_final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\ heap_wf (freeze (output_state out)) /\
    addresses rho w l (denote rho' (output_value out)) /\
    K out = (true,local_final) /\ log_valid pred nl local_final /\h(freeze(output_state out))=h(freeze s).
Proof.
 revert s n log K final; induction l as[x|receiver|base IH field|base index op];
 intros s n log K final Sound Model Wf Bs Bl Keep Run Valid; cbn in Run,Bl.
 - destruct(get_local x(gamma(freeze s)))as[a|]eqn:Get; [|discriminate].
   exists rho,(Answer s a n log),final; cbn. split; [intros y H; reflexivity|].
   split; [lia|]. split; [exact Bs|]. split; [eapply get_local_bounded; eauto|].
   split; [exact Model|]. split; [exact Wf|]. split; [|auto].
   constructor; eapply get_local_sound; [exact(proj1(proj2(proj2 Model)))|exact Get].
 - destruct(@ceval_sound_same_heap_wf receiver pred nl rho Executing check s w n log K final
     Sound Model Wf Bs Bl ltac:(discriminate)Keep Run Valid)
     as(rho1 & out & done & Agree & Le & Bound & Value & Meaning & Wf1 & Eval & End & Good & Heap).
   exists rho1,out,done; split; [exact Agree|]. split; [exact Le|]. split; [exact Bound|].
   split; [exact Value|]. split; [exact Meaning|]. split; [exact Wf1|]. split; [constructor; exact Eval|auto].
 - destruct(IH s n log(fun out=>K(return_unary field out))final Sound Model Wf Bs Bl
     ltac:(intros out v H; apply(Keep(return_unary field out)v H))Run Valid)
     as(rho1 & out & done & Agree & Le & Bound & Value & Meaning & Wf1 & Addr & End & Good & Heap).
   exists rho1,(return_unary field out),done; split; [exact Agree|]. split; [exact Le|]. split; [exact Bound|].
   split; [exact Value|]. split; [exact Meaning|]. split; [exact Wf1|]. split; [constructor; exact Addr|auto].
 - apply below_app in Bl as[BaseVars IndexVars].
   set(Tail:=fun a=>ceval Executing check(output_state a)index(next_symbol a)(output_log a)(fun b=>K(return_binary op a b)))in *.
   assert(kont_keeps_log Tail)as TailKeep.
   { intros a v H; apply ceval_keeps_log; [intros b u Member; apply(Keep(return_binary op a b)u Member)|exact H]. }
   destruct(@ceval_sound_same_heap_wf base pred nl rho Executing check s w n log Tail final
     Sound Model Wf Bs BaseVars ltac:(discriminate)TailKeep Run Valid)
     as(rho1 & a & logs & A1 & L1 & B1 & V1 & M1 & W1 & E1 & Step & Valid1 & Heap1).
   destruct(@ceval_sound_same_heap_wf index pred nl rho1 Executing check(output_state a)w(next_symbol a)(output_log a)
     (fun b=>K(return_binary op a b))logs Sound M1 W1 B1(@below_mono n(next_symbol a)_ L1 IndexVars)
     ltac:(discriminate)ltac:(intros b v H; apply(Keep(return_binary op a b)v H))Step Valid1)
     as(rho2 & b & done & A2 & L2 & B2 & V2 & M2 & W2 & E2 & End & Good & Heap2).
   assert(h(freeze(output_state b))=h(freeze s))as Heap by congruence.
   exists rho2,(return_binary op a b),done; split.
   + intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt).
   + split; [cbn; lia|]. split; [exact B2|]. split.
     * apply below_app; split; [exact(@below_mono(next_symbol a)(next_symbol b)_ L2 V1)|exact V2].
     * split; [exact M2|]. split; [exact W2|]. split; [|auto].
       cbn; apply Address_index.
       -- rewrite(@term_below_agree(next_symbol a)rho1 rho2(output_value a)V1 A2); exact E1.
       -- eapply cevaluates_agree; [|exact E2]. intros z Member; symmetry.
          exact(bounded_agreement IndexVars A1 z Member).
Qed.

