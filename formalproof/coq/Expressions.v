From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes.
Import ListNotations.
Set Implicit Arguments.

(* Straight expression fragment; conditional/short-circuit forms are added by
   branch composition, not silently treated as eager primitive operators. *)
Inductive expr :=
  | EValue (t : term)
  | ELocal (x T : nat)
  | ERead (receiver : expr) (T : nat)
  | EUnary (op : nat -> nat) (arg : expr)
  | EBinary (op : nat -> nat -> nat) (left right : expr).
Fixpoint expr_vars e := match e with
  | EValue t => term_vars t | ELocal _ _ => []
  | ERead a _ | EUnary _ a => expr_vars a
  | EBinary _ a b => expr_vars a ++ expr_vars b end.
Fixpoint get_local (x : nat) (gs : list (nat * term)) : option term :=
  match gs with [] => None | (y,a)::rest => if Nat.eqb x y then Some a else get_local x rest end.
Lemma get_local_member x gs a : get_local x gs = Some a -> In (x,a) gs.
Proof.
  induction gs as [|[y t] gs IH]; simpl; intro H; [discriminate|].
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E; subst. inversion H; subst; auto.
  - right; auto.
Qed.
Lemma get_local_sound rho gs env x a : env_matches rho gs env ->
  get_local x gs = Some a -> env x = Some (denote rho a).
Proof.
  intros Model Found; unfold env_matches in Model; rewrite Forall_forall in Model.
  exact (Model (x,a) (get_local_member x gs Found)).
Qed.
Lemma get_local_bounded n s x a : bounded_state n s ->
  get_local x (gamma (freeze s)) = Some a -> below n (term_vars a).
Proof.
  intros B Found.
  exact (@below_flat_member (nat*term) (fun xt => term_vars (snd xt)) n (gamma (freeze s))
    (x,a) (bound_gamma B) (get_local_member x _ Found)).
Qed.

Record answer := Answer { output_state : state; output_value : term;
  next_symbol : nat; output_log : list hybrid_vc }.
Definition read_answer mode check s a T n log :=
  match mode_read_step mode check s a T n log with
  | Some (s',t,log') => Some (Answer s' t (S n) log') | None => None end.
Fixpoint eval_step mode check s e n log : option answer :=
  match e with
  | EValue t => Some (Answer s t n log)
  | ELocal x T => match get_local x (gamma (freeze s)) with
      Some a => read_answer mode check s a T n log | None => None end
  | ERead e T => match eval_step mode check s e n log with
      Some a => read_answer mode check (output_state a) (output_value a) T (next_symbol a) (output_log a)
      | None => None end
  | EUnary op e => match eval_step mode check s e n log with
      Some a => Some (Answer (output_state a) (Unary op (output_value a)) (next_symbol a) (output_log a))
      | None => None end
  | EBinary op e1 e2 => match eval_step mode check s e1 n log with
      Some a => match eval_step mode check (output_state a) e2 (next_symbol a) (output_log a) with
        Some b => Some (Answer (output_state b) (Binary op (output_value a) (output_value b))
          (next_symbol b) (output_log b)) | None => None end
      | None => None end end.
Definition eval {R : Type} mode check s e n log (Q : answer -> R) (failure : R) :=
  match eval_step mode check s e n log with Some a => Q a | None => failure end.

Lemma read_answer_bounded mode check s a T n log out :
  bounded_state n s -> below n (term_vars a) -> read_answer mode check s a T n log = Some out ->
  n <= next_symbol out /\ bounded_state (next_symbol out) (output_state out) /\
  below (next_symbol out) (term_vars (output_value out)).
Proof.
  intros Bs Ba E; unfold read_answer in E.
  destruct (mode_read_step mode check s a T n log) as [[[s' t] log']|] eqn:Step; [|discriminate].
  inversion E; subst; simpl. split; [lia|]. eapply mode_read_bounded; eauto.
Qed.
Theorem eval_bounded e : forall mode check s n log out,
  bounded_state n s -> below n (expr_vars e) -> eval_step mode check s e n log = Some out ->
  n <= next_symbol out /\ bounded_state (next_symbol out) (output_state out) /\
  below (next_symbol out) (term_vars (output_value out)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2];
    intros mode check s n log out Bs Be E; simpl in E,Be.
  - inversion E; subst; simpl; auto.
  - destruct (get_local x (gamma (freeze s))) as [a|] eqn:Get; [|discriminate].
    eapply read_answer_bounded; [exact Bs|eapply get_local_bounded; eauto|exact E].
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    destruct (IH _ _ _ _ _ _ Bs Be Left) as [Le [Ba Bt]].
    destruct (@read_answer_bounded mode check (output_state a) (output_value a) T
      (next_symbol a) (output_log a) out Ba Bt E) as [Le' [Bo Bv]].
    repeat split; auto; lia.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    inversion E; subst; simpl. exact (IH _ _ _ _ _ _ Bs Be Left).
  - apply below_app in Be as [B1 B2].
    destruct (eval_step mode check s e1 n log) as [a|] eqn:Left; [|discriminate].
    destruct (eval_step mode check (output_state a) e2 (next_symbol a) (output_log a)) as [b|] eqn:Right; [|discriminate].
    inversion E; subst; simpl.
    destruct (IH1 _ _ _ _ _ _ Bs B1 Left) as [L1 [Ba Bt]].
    assert (below (next_symbol a) (expr_vars e2)) as B2' by (eapply below_mono; eauto).
    destruct (IH2 _ _ _ _ _ _ Ba B2' Right) as [L2 [Bb Bu]].
    split; [lia|]. split; [exact Bb|]. apply below_app; split; auto.
    eapply below_mono; eauto.
Qed.

Lemma read_answer_log mode check s a T n log out : read_answer mode check s a T n log = Some out ->
  forall v, In v log -> In v (output_log out).
Proof.
  unfold read_answer; destruct (mode_read_step mode check s a T n log) as [[[s' t] log']|] eqn:E;
    intro H; [inversion H; subst; eapply mode_read_log_extends; eauto|discriminate].
Qed.
Theorem eval_log_extends e : forall mode check s n log out,
  eval_step mode check s e n log = Some out -> forall v, In v log -> In v (output_log out).
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2];
    intros mode check s n log out E v Hin; simpl in E.
  - inversion E; subst; exact Hin.
  - destruct (get_local x (gamma (freeze s))); [eapply read_answer_log; eauto|discriminate].
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    eapply read_answer_log; [exact E|]. eapply IH; eauto.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    inversion E; subst; simpl; eapply IH; eauto.
  - destruct (eval_step mode check s e1 n log) as [a|] eqn:Left; [|discriminate].
    destruct (eval_step mode check (output_state a) e2 (next_symbol a) (output_log a)) as [b|] eqn:Right; [|discriminate].
    inversion E; subst; simpl. eapply IH2; [exact Right|]. eapply IH1; eauto.
Qed.
Lemma log_valid_subset pred nl xs ys : (forall v, In v xs -> In v ys) ->
  log_valid pred nl ys -> log_valid pred nl xs.
Proof. unfold log_valid; rewrite !Forall_forall; intros Sub V v Hin; apply V, Sub, Hin. Qed.

Inductive evaluates (rho : valuation) (w : world) : expr -> nat -> Prop :=
  | Eval_value t : evaluates rho w (EValue t) (denote rho t)
  | Eval_local x T a v : wenv w x = Some a -> wperm w a -> a <> 0 ->
      wmem w a = Some (T,Some v) -> evaluates rho w (ELocal x T) v
  | Eval_read e T a v : evaluates rho w e a -> wperm w a -> a <> 0 ->
      wmem w a = Some (T,Some v) -> evaluates rho w (ERead e T) v
  | Eval_unary op e v : evaluates rho w e v -> evaluates rho w (EUnary op e) (op v)
  | Eval_binary op e1 e2 v1 v2 : evaluates rho w e1 v1 -> evaluates rho w e2 v2 ->
      evaluates rho w (EBinary op e1 e2) (op v1 v2).
Lemma evaluates_deterministic rho w e v : evaluates rho w e v ->
  forall v', evaluates rho w e v' -> v = v'.
Proof.
  intro E; induction E; intros v' E'; inversion E'; subst; eauto; try congruence.
  - assert (a = a0) by (eapply IHE; eauto); subst; congruence.
Qed.
Lemma evaluates_agree rho rho' w e v :
  agree_on (expr_vars e) rho rho' -> evaluates rho w e v -> evaluates rho' w e v.
Proof.
  intros Agree E; induction E.
  - simpl in Agree; rewrite (term_agree t Agree); constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; auto.
  - constructor.
    + apply IHE1; intros x Hin; apply Agree; simpl; apply in_or_app; auto.
    + apply IHE2; intros x Hin; apply Agree; simpl; apply in_or_app; auto.
Qed.
Lemma term_below_agree n rho rho' t : below n (term_vars t) -> agrees_below n rho rho' ->
  denote rho' t = denote rho t.
Proof. intros B A; apply term_agree; intros x Hin; apply A; apply B; auto. Qed.
Lemma expr_below_agree n rho rho' e : below n (expr_vars e) -> agrees_below n rho rho' ->
  agree_on (expr_vars e) rho rho'.
Proof. intros B A x H; symmetry; apply A; apply B; auto. Qed.

Lemma read_answer_sound pred nl rho mode check s w a T n log out :
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n (term_vars a) ->
  (mode = Producing -> read_access a T rho w) ->
  read_answer mode check s a T n log = Some out -> log_valid pred nl (output_log out) ->
  exists rho', agrees_below n rho rho' /\ models pred nl rho' (output_state out) w /\
    models_cell rho' (wmem w) (wperm w) (Cell a T (Some (output_value out))).
Proof.
  intros Sound Model Bs Ba Frame E Valid; unfold read_answer in E.
  destruct (mode_read_step mode check s a T n log) as [[[s' t] log']|] eqn:Step; [|discriminate].
  inversion E; subst; simpl in *; eapply mode_read_sound; eauto.
Qed.

Theorem eval_sound e : forall pred nl rho mode check s w n log out,
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n (expr_vars e) ->
  (mode = Producing -> exists v, evaluates rho w e v) ->
  eval_step mode check s e n log = Some out -> log_valid pred nl (output_log out) ->
  exists rho', agrees_below n rho rho' /\ models pred nl rho' (output_state out) w /\
    evaluates rho w e (denote rho' (output_value out)).
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2];
    intros pred nl rho mode check s w n log out Sound Model Bs Be Frame Step Valid; simpl in Step,Be.
  - inversion Step; subst; exists rho; split; [intros y _; reflexivity|].
    split; [exact Model|constructor].
  - destruct (get_local x (gamma (freeze s))) as [a|] eqn:Get; [|discriminate].
    assert (below n (term_vars a)) as Ba by (eapply get_local_bounded; eauto).
    assert (wenv w x = Some (denote rho a)) as Env.
    { destruct Model as [_ [_ [Env _]]]; eapply get_local_sound; eauto. }
    assert (mode = Producing -> read_access a T rho w) as Access.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst.
      match goal with H : wenv w x = Some ?b |- _ =>
        assert (b = denote rho a) by congruence; subst b end.
      unfold read_access; eauto. }
    destruct (@read_answer_sound pred nl rho mode check s w a T n log out Sound Model Bs Ba Access Step Valid)
      as [rho' [Agree [M Cell]]].
    exists rho'; split; [exact Agree|]. split; [exact M|].
    unfold models_cell, addr in Cell; cbn [address contents ctype] in Cell.
    rewrite (@term_below_agree n rho rho' a Ba Agree) in Cell.
    destruct Cell as [Own [Nonzero Value]]. eapply Eval_local; eauto.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    assert (log_valid pred nl (output_log a)) as Va.
    { eapply log_valid_subset; [eapply read_answer_log; exact Step|exact Valid]. }
    assert (mode = Producing -> exists v, evaluates rho w e v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst; eauto. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be Fa Left Va) as [rho1 [A1 [M1 E1]]].
    destruct (@eval_bounded e mode check s n log a Bs Be Left) as [Le [B1 Bt]].
    assert (mode = Producing -> read_access (output_value a) T rho1 w) as Access.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst.
      match goal with H : evaluates rho w e ?b |- _ =>
        assert (b = denote rho1 (output_value a)) by (eapply evaluates_deterministic; eauto); subst b end.
      unfold read_access; eauto. }
    destruct (@read_answer_sound pred nl rho1 mode check (output_state a) w (output_value a) T
      (next_symbol a) (output_log a) out Sound M1 B1 Bt Access Step Valid) as [rho2 [A2 [M2 Cell]]].
    exists rho2; split.
    + intros y Hy; rewrite A2; [apply A1; exact Hy|lia].
    + split; [exact M2|]. unfold models_cell, addr in Cell; cbn [address contents ctype] in Cell.
      rewrite (@term_below_agree (next_symbol a) rho1 rho2 (output_value a) Bt A2) in Cell.
      destruct Cell as [Own [Nonzero Value]]. eapply Eval_read; eauto.
  - destruct (eval_step mode check s e n log) as [a|] eqn:Left; [|discriminate].
    inversion Step; subst; simpl in Valid.
    assert (mode = Producing -> exists v, evaluates rho w e v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst; eauto. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be Fa Left Valid) as [rho' [A [M E]]].
    exists rho'; split; [exact A|]. split; [exact M|]. simpl; constructor; exact E.
  - apply below_app in Be as [Be1 Be2].
    destruct (eval_step mode check s e1 n log) as [a|] eqn:Left; [|discriminate].
    destruct (eval_step mode check (output_state a) e2 (next_symbol a) (output_log a)) as [b|] eqn:Right; [|discriminate].
    inversion Step; subst; simpl in Valid.
    assert (log_valid pred nl (output_log a)) as Va.
    { eapply log_valid_subset; [eapply eval_log_extends; exact Right|exact Valid]. }
    assert (mode = Producing -> exists v, evaluates rho w e1 v) as Fa.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst; eauto. }
    destruct (IH1 _ _ _ _ _ _ _ _ _ _ Sound Model Bs Be1 Fa Left Va) as [rho1 [A1 [M1 E1]]].
    destruct (@eval_bounded e1 mode check s n log a Bs Be1 Left) as [Le [B1 Bt]].
    assert (below (next_symbol a) (expr_vars e2)) as Be2' by (eapply below_mono; eauto).
    pose proof (@expr_below_agree n rho rho1 e2 Be2 A1) as AgreeExpr.
    assert (mode = Producing -> exists v, evaluates rho1 w e2 v) as Fb.
    { intro Mode; destruct (Frame Mode) as [v E]; inversion E; subst.
      eexists; eapply evaluates_agree; [exact AgreeExpr|eauto]. }
    destruct (IH2 _ _ _ _ _ _ _ _ _ _ Sound M1 B1 Be2' Fb Right Valid) as [rho2 [A2 [M2 E2]]].
    exists rho2; split.
    + intros y Hy; rewrite A2; [apply A1; exact Hy|lia].
    + split; [exact M2|]. simpl.
      rewrite (@term_below_agree (next_symbol a) rho1 rho2 (output_value a) Bt A2).
      constructor; [exact E1|]. eapply evaluates_agree; [|exact E2].
      intros y Hin; symmetry; apply AgreeExpr; exact Hin.
Qed.

(* CPS version with failure=False; success is required, and the continuation
   only receives a result whose concrete value has been established. *)
Theorem eval_cps_sound e pred nl rho mode check s w n log (Q : answer -> Prop) :
  symcheck_sound check -> models pred nl rho s w -> bounded_state n s -> below n (expr_vars e) ->
  (mode = Producing -> exists v, evaluates rho w e v) -> eval_step mode check s e n log <> None ->
  (forall out, eval_step mode check s e n log = Some out -> log_valid pred nl (output_log out)) ->
  (forall rho' out, agrees_below n rho rho' -> models pred nl rho' (output_state out) w ->
    evaluates rho w e (denote rho' (output_value out)) -> Q out) ->
  eval mode check s e n log Q False.
Proof.
  intros Sound Model Bs Be Frame Success Checks Cont.
  unfold eval; destruct (eval_step mode check s e n log) as [out|] eqn:Step; [|contradiction].
  destruct (@eval_sound e pred nl rho mode check s w n log out Sound Model Bs Be Frame Step
    (Checks _ eq_refl)) as [rho' [A [M E]]]. eapply Cont; eauto.
Qed.

Theorem eval_consuming_freeze e : forall check s n log out,
  eval_step Consuming check s e n log = Some out -> freeze (output_state out) = freeze s.
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2]; intros check s n log out Step; simpl in Step.
  - inversion Step; reflexivity.
  - destruct (get_local x (gamma (freeze s))) as [a|]; [|discriminate].
    unfold read_answer in Step.
    destruct (mode_read_step Consuming check s a T n log) as [[[s' t] log']|] eqn:E; [|discriminate].
    inversion Step; subst; simpl; eapply consuming_freeze_unchanged; eauto.
  - destruct (eval_step Consuming check s e n log) as [a|] eqn:Left; [|discriminate].
    unfold read_answer in Step.
    destruct (mode_read_step Consuming check (output_state a) (output_value a) T (next_symbol a) (output_log a))
      as [[[s' t] log']|] eqn:E; [|discriminate].
    inversion Step; subst; simpl.
    transitivity (freeze (output_state a)); [eapply consuming_freeze_unchanged; exact E|eapply IH; exact Left].
  - destruct (eval_step Consuming check s e n log) as [a|] eqn:Left; [|discriminate].
    inversion Step; subst; simpl; eapply IH; exact Left.
  - destruct (eval_step Consuming check s e1 n log) as [a|] eqn:Left; [|discriminate].
    destruct (eval_step Consuming check (output_state a) e2 (next_symbol a) (output_log a)) as [b|] eqn:Right; [|discriminate].
    inversion Step; subst; simpl.
    transitivity (freeze (output_state a)); [eapply IH2; exact Right|eapply IH1; exact Left].
Qed.
Theorem eval_producing_log e : forall check s n log out,
  eval_step Producing check s e n log = Some out -> output_log out = log.
Proof.
  induction e as [t|x T|e IH T|op e IH|op e1 IH1 e2 IH2]; intros check s n log out Step; simpl in Step.
  - inversion Step; reflexivity.
  - destruct (get_local x (gamma (freeze s))) as [a|]; [|discriminate].
    unfold read_answer in Step.
    destruct (mode_read_step Producing check s a T n log) as [[[s' t] log']|] eqn:E; [|discriminate].
    inversion Step; subst; simpl; apply (proj1 (@producing_log_unchanged check s a T n log s' t log' E)).
  - destruct (eval_step Producing check s e n log) as [a|] eqn:Left; [|discriminate].
    unfold read_answer in Step.
    destruct (mode_read_step Producing check (output_state a) (output_value a) T (next_symbol a) (output_log a))
      as [[[s' t] log']|] eqn:E; [|discriminate].
    inversion Step; subst; simpl.
    transitivity (output_log a); [eapply producing_log_unchanged; exact E|eapply IH; exact Left].
  - destruct (eval_step Producing check s e n log) as [a|] eqn:Left; [|discriminate].
    inversion Step; subst; simpl; eapply IH; exact Left.
  - destruct (eval_step Producing check s e1 n log) as [a|] eqn:Left; [|discriminate].
    destruct (eval_step Producing check (output_state a) e2 (next_symbol a) (output_log a)) as [b|] eqn:Right; [|discriminate].
    inversion Step; subst; simpl.
    transitivity (output_log a); [eapply IH2; exact Right|eapply IH1; exact Left].
Qed.
