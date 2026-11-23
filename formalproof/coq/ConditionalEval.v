From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions EvalTrace BranchCPS.
Import ListNotations.
Set Implicit Arguments.

Inductive cexpr :=
  | CAtom (e : expr)
  | CIf (guard yes no : cexpr)
  | CUnary (op : nat -> nat) (arg : cexpr)
  | CBinary (op : nat -> nat -> nat) (left right : cexpr)
  | CRead (receiver : cexpr) (T : nat).
Fixpoint cexpr_vars e := match e with
  | CAtom a => expr_vars a | CIf a b c => cexpr_vars a ++ cexpr_vars b ++ cexpr_vars c
  | CUnary _ a | CRead a _ => cexpr_vars a
  | CBinary _ a b => cexpr_vars a ++ cexpr_vars b end.
Definition truth_value n := if Nat.eqb n 0 then 0 else 1.
Definition short_and a b := CIf a (CUnary truth_value b) (CAtom (EValue (Lit 0))).
Definition short_or a b := CIf a (CAtom (EValue (Lit 1))) (CUnary truth_value b).
Definition truthy t := sprop_not (sprop_eq t (Lit 0)).
Definition kont := answer -> bool * list hybrid_vc.
Definition kont_keeps_log (K : kont) := forall out v,
  In v (output_log out) -> In v (snd (K out)).
Definition return_unary op a := Answer (output_state a) (Unary op (output_value a)) (next_symbol a) (output_log a).
Definition return_binary op a b := Answer (output_state b)
  (Binary op (output_value a) (output_value b)) (next_symbol b) (output_log b).
Fixpoint ceval mode check s e n log (K : kont) : bool * list hybrid_vc := match e with
  | CAtom a => match eval_attempt mode check s a n log with
      Done out => K out | Failed failed_log => (false,failed_log) end
  | CIf g yes no => ceval mode check s g n log (fun a =>
      BranchCPS.branch check (output_state a) (truthy (output_value a))
        (fun st lt => ceval mode check st yes (next_symbol a) lt K)
        (fun sf lf => ceval mode check sf no (next_symbol a) lf K) (output_log a))
  | CUnary op a => ceval mode check s a n log (fun out => K (return_unary op out))
  | CBinary op a b => ceval mode check s a n log (fun out =>
      ceval mode check (output_state out) b (next_symbol out) (output_log out)
        (fun out' => K (return_binary op out out')))
  | CRead a T => ceval mode check s a n log (fun out =>
      match read_attempt mode check (output_state out) (output_value out) T (next_symbol out) (output_log out) with
      | Done out' => K out' | Failed failed_log => (false,failed_log) end)
  end.
Theorem ceval_keeps_log e : forall mode check s n log K,
  kont_keeps_log K -> forall v, In v log -> In v (snd (ceval mode check s e n log K)).
Proof.
  induction e as [a|g IHg y IHy f IHf|op a IH|op a IHa b IHb|a IH T];
    intros mode check s n log K Keep v Hin; simpl.
  - pose proof (@eval_attempt_keeps_log a mode check s n log v Hin) as H.
    destruct (eval_attempt mode check s a n log) as [out|]; simpl in *; auto.
  - apply IHg; [|exact Hin]. intros out u Hu.
    apply branch_keeps_log; auto;
      intros st lt z Hz; [apply IHy|apply IHf]; auto.
  - apply IH; [|exact Hin]. intros out u Hu; apply Keep; exact Hu.
  - apply IHa; [|exact Hin]. intros out u Hu.
    apply IHb; [|exact Hu]. intros out' z Hz; apply Keep; exact Hz.
  - apply IH; [|exact Hin]. intros out u Hu.
    pose proof (@read_attempt_keeps_log mode check (output_state out) (output_value out) T
      (next_symbol out) (output_log out) u Hu) as H.
    destruct (read_attempt mode check (output_state out) (output_value out) T (next_symbol out) (output_log out))
      as [out'|]; simpl in *; auto.
Qed.

Lemma assume_bounded n s P : bounded_state n s -> below n (prop_vars P) -> bounded_state n (assume s P).
Proof.
  intros Bs Bp x H; destruct s as [[b ns hs os gs ps] vs];
    unfold bounded_state, snapshot_vars, assume, with_pi, below in *; simpl in *.
  repeat rewrite in_app_iff in H; repeat setoid_rewrite in_app_iff in Bs; firstorder.
Qed.
Lemma truthy_bounded n t : below n (term_vars t) -> below n (prop_vars (truthy t)).
Proof. simpl; intros B; apply below_app; split; auto. intros x H; contradiction. Qed.

Inductive cevaluates (rho : valuation) (w : world) : cexpr -> nat -> Prop :=
  | CE_atom e v : evaluates rho w e v -> cevaluates rho w (CAtom e) v
  | CE_if_true g y f b v : cevaluates rho w g b -> b <> 0 -> cevaluates rho w y v ->
      cevaluates rho w (CIf g y f) v
  | CE_if_false g y f v : cevaluates rho w g 0 -> cevaluates rho w f v ->
      cevaluates rho w (CIf g y f) v
  | CE_unary op e v : cevaluates rho w e v -> cevaluates rho w (CUnary op e) (op v)
  | CE_binary op a b v u : cevaluates rho w a v -> cevaluates rho w b u ->
      cevaluates rho w (CBinary op a b) (op v u)
  | CE_read a T p v : cevaluates rho w a p -> wperm w p -> p <> 0 ->
      wmem w p = Some (T,Some v) -> cevaluates rho w (CRead a T) v.
Lemma cevaluates_deterministic rho w e v : cevaluates rho w e v ->
  forall u, cevaluates rho w e u -> v = u.
Proof.
  intro E; induction E; intros value Other; inversion Other; subst.
  - eapply evaluates_deterministic; eauto.
  - eauto.
  - assert (b = 0) by (eapply IHE1; eauto); contradiction.
  - assert (b = 0) by (symmetry; eapply IHE1; eauto); contradiction.
  - eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - assert (p = p0) by (eapply IHE; eauto); subst; congruence.
Qed.
Lemma cevaluates_agree rho rho' w e v : agree_on (cexpr_vars e) rho rho' ->
  cevaluates rho w e v -> cevaluates rho' w e v.
Proof.
  intros Agree E; induction E.
  - constructor; eapply evaluates_agree; eauto.
  - eapply CE_if_true; [apply IHE1|exact H|apply IHE2];
      intros x Hin; apply Agree; simpl; repeat rewrite in_app_iff; tauto.
  - eapply CE_if_false; [apply IHE1|apply IHE2];
      intros x Hin; apply Agree; simpl; repeat rewrite in_app_iff; tauto.
  - constructor; auto.
  - constructor; [apply IHE1|apply IHE2];
      intros x Hin; apply Agree; simpl; repeat rewrite in_app_iff; tauto.
  - econstructor; eauto.
Qed.

(* This result describes the actual invocation of K, not only a hypothetical
   postcondition. It therefore composes with source branch failure recovery. *)
Definition source_result pred nl rho w n e (K : kont) :=
  exists rho' out final,
    agrees_below n rho rho' /\ n <= next_symbol out /\
    bounded_state (next_symbol out) (output_state out) /\
    below (next_symbol out) (term_vars (output_value out)) /\
    models pred nl rho' (output_state out) w /\
    cevaluates rho w e (denote rho' (output_value out)) /\
    K out = (true,final) /\ log_valid pred nl final.

Lemma cexpr_below_agree n rho rho' e : below n (cexpr_vars e) -> agrees_below n rho rho' ->
  agree_on (cexpr_vars e) rho rho'.
Proof. intros B A x H; symmetry; apply A; apply B; auto. Qed.
Lemma if_true_framed rho w g y f b :
  (exists v, cevaluates rho w (CIf g y f) v) -> cevaluates rho w g b -> b <> 0 ->
  exists v, cevaluates rho w y v.
Proof.
  intros [v E] Guard Nonzero; inversion E; subst; eauto.
  assert (b = 0) by (eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma if_false_framed rho w g y f :
  (exists v, cevaluates rho w (CIf g y f) v) -> cevaluates rho w g 0 ->
  exists v, cevaluates rho w f v.
Proof.
  intros [v E] Guard; inversion E; subst; eauto.
  assert (b = 0) by (eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma pack_result pred nl rho rho' w n e K out final :
  agrees_below n rho rho' -> n <= next_symbol out ->
  bounded_state (next_symbol out) (output_state out) ->
  below (next_symbol out) (term_vars (output_value out)) ->
  models pred nl rho' (output_state out) w -> cevaluates rho w e (denote rho' (output_value out)) ->
  K out = (true,final) -> log_valid pred nl final -> source_result pred nl rho w n e K.
Proof. intros A B C D E F G H; exists rho',out,final; tauto. Qed.
Lemma read_attempt_success mode check s a T n log out :
  read_attempt mode check s a T n log = Done out -> read_answer mode check s a T n log = Some out.
Proof. unfold read_attempt; destruct (read_answer mode check s a T n log); congruence. Qed.

Theorem ceval_sound e : forall pred nl rho mode check s w n log K final,
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n (cexpr_vars e) ->
  (mode = Producing -> exists v, cevaluates rho w e v) -> kont_keeps_log K ->
  ceval mode check s e n log K = (true,final) -> log_valid pred nl final ->
  source_result pred nl rho w n e K.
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
    eapply (@pack_result pred nl rho rho' w n _ K out final); eauto. constructor; exact Eval.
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
      as [rho1 [out [guardlog [A1 [Le [Bstate [Bt [M1 [Evalg [GuardRun GuardValid]]]]]]]]]].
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
        as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evalf [EndRun EndValid]]]]]]]]]].
      assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
      eapply (@pack_result pred nl rho rho2 w n _ K out2 endlog); try eassumption; [lia|].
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
        as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evaly [EndRun EndValid]]]]]]]]]].
      assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
      eapply (@pack_result pred nl rho rho2 w n _ K out2 endlog); try eassumption; [lia|].
      eapply CE_if_true; [exact Evalg|exact Nonzero|].
      eapply cevaluates_agree; [|exact Evaly]. intros z Hin; symmetry; apply Ay; exact Hin.
  - set (Ku := fun out => K (return_unary op out)) in *.
    assert (kont_keeps_log Ku) as Kkeep by (intros out v H; apply Keep; exact H).
    assert (mode = Producing -> exists v, cevaluates rho w a v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be Fa Kkeep Run Valid)
      as [rho1 [out [endlog [A [Le [Bstate [Bt [M [Eval [EndRun EndValid]]]]]]]]]].
    eapply (@pack_result pred nl rho rho1 w n _ K (return_unary op out) endlog); try eassumption.
    simpl; constructor; exact Eval.
  - apply below_app in Be as [Ba Bb].
    set (Ka := fun out => ceval mode check (output_state out) b (next_symbol out) (output_log out)
      (fun out' => K (return_binary op out out'))) in *.
    assert (kont_keeps_log Ka) as Kkeep.
    { intros out v H; apply ceval_keeps_log; auto. intros out' u Hu; apply Keep; exact Hu. }
    assert (mode = Producing -> exists v, cevaluates rho w a v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst; eauto. }
    destruct (IHa _ _ _ _ _ _ _ _ _ _ _ Sound Model Bs Ba Fa Kkeep Run Valid)
      as [rho1 [out1 [log1 [A1 [Le1 [B1 [Bt1 [M1 [Evala [Runb Validb]]]]]]]]]].
    assert (below (next_symbol out1) (cexpr_vars b)) as Bb' by (eapply below_mono; eauto).
    assert (agree_on (cexpr_vars b) rho rho1) as Ab by (exact (@cexpr_below_agree n rho rho1 b Bb A1)).
    assert (mode = Producing -> exists v, cevaluates rho1 w b v) as Fb.
    { intro Mode; destruct (Frame Mode) as [v V]; inversion V; subst.
      eexists; eapply cevaluates_agree; [exact Ab|eauto]. }
    assert (kont_keeps_log (fun out => K (return_binary op out1 out))) as Bkeep
      by (intros out v H; apply Keep; exact H).
    unfold Ka in Runb.
    destruct (IHb _ _ _ _ _ _ _ _ _ _ _ Sound M1 B1 Bb' Fb Bkeep Runb Validb)
      as [rho2 [out2 [endlog [A2 [Le2 [B2 [Bt2 [M2 [Evalb [EndRun EndValid]]]]]]]]]].
    assert (agrees_below n rho rho2) as A by (intros z Hz; rewrite A2; [apply A1|]; lia).
    assert (below (next_symbol out2) (term_vars (output_value (return_binary op out1 out2)))) as Bout.
    { simpl; apply below_app; split; auto; eapply below_mono; eauto. }
    eapply (@pack_result pred nl rho rho2 w n _ K (return_binary op out1 out2) endlog);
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
      as [rho1 [out1 [log1 [A1 [Le1 [B1 [Bt1 [M1 [Evala [ReadRun ReadValid]]]]]]]]]].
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
    eapply (@pack_result pred nl rho rho2 w n _ K out2 log1); try eassumption; [lia|].
    unfold models_cell,addr in Cell; cbn [address contents ctype] in Cell.
    rewrite (@term_below_agree (next_symbol out1) rho1 rho2 (output_value out1) Bt1 A2) in Cell.
    destruct Cell as [Own [Nonzero Value]]. eapply CE_read; eauto.
Qed.
