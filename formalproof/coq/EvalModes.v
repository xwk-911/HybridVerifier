From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS.
Import ListNotations.
Set Implicit Arguments.

Inductive eval_mode := Executing | Producing | Consuming.
Definition below (n : nat) (xs : list nat) := forall x, In x xs -> x < n.
Definition agrees_below n (rho rho' : valuation) := forall x, x < n -> rho' x = rho x.
Definition bounded_state n s := below n (snapshot_vars (freeze s)).
Lemma below_app n xs ys : below n (xs ++ ys) <-> below n xs /\ below n ys.
Proof. unfold below; rewrite Forall_forall in * || idtac; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma below_mono n m xs : n <= m -> below n xs -> below m xs.
Proof. unfold below; intros Le B x H; specialize (B x H); lia. Qed.
Lemma below_no_self n xs : below n xs -> ~ In n xs.
Proof. intros B H; specialize (B n H); lia. Qed.
Lemma below_flat_member {A : Type} (f : A -> list nat) n xs a :
  below n (flat_map f xs) -> In a xs -> below n (f a).
Proof. intros B Hin x Hx; apply B; apply in_flat_map; eauto. Qed.
Lemma bound_h n s : bounded_state n s -> below n (flat_map resource_vars (h (freeze s))).
Proof. intros B x H; apply B; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. Qed.
Lemma bound_hopt n s : bounded_state n s -> below n (flat_map resource_vars (hopt (freeze s))).
Proof. intros B x H; apply B; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. Qed.
Lemma bound_gamma n s : bounded_state n s ->
  below n (flat_map (fun xt => term_vars (snd xt)) (gamma (freeze s))).
Proof. intros B x H; apply B; unfold snapshot_vars; repeat rewrite in_app_iff; tauto. Qed.
Lemma bound_lookup check s a T hs t n :
  below n (flat_map resource_vars hs) ->
  lookup check (pi (freeze s)) a T hs = Some t -> below n (term_vars t).
Proof.
  intros B Found. destruct (@lookup_witness check (pi (freeze s)) a T hs t Found)
    as [b [Hin _]].
  pose proof (@below_flat_member resource resource_vars n hs _ B Hin) as K.
  simpl in K; apply below_app in K; tauto.
Qed.
Lemma bound_add_optimistic n s a T t : bounded_state n s ->
  below n (term_vars a) -> below n (term_vars t) -> bounded_state n (add_optimistic s a T t).
Proof.
  intros Bs Ba Bt x Hin.
  destruct s as [[b ns hs os gs ps] vs]; unfold bounded_state, snapshot_vars, below in *; simpl in *.
  repeat rewrite in_app_iff in Hin.
  repeat setoid_rewrite in_app_iff in Bs.
  firstorder.

Qed.

(* Producing suppresses read checks; soundness then requires the framing
   evidence of the assertion being produced. Consuming retains VCs but neither
   extends H? nor pi. All variants still thread a separate fresh-name supply. *)
Definition mode_check mode s a T log := match mode with
  | Producing => (s,log) | _ => addcheck s 0 (read_access a T) log end.
Definition mode_extend mode s a T t := match mode with
  | Consuming => s | _ => add_optimistic s a T t end.
Definition mode_read_step mode check s a T n log :=
  match lookup check (pi (freeze s)) a T (h (freeze s)) with
  | Some t => Some (s,t,log)
  | None => match lookup check (pi (freeze s)) a T (hopt (freeze s)) with
    | Some t => Some (s,t,log)
    | None => if isHybrid (freeze s) then
        let '(s',log') := mode_check mode s a T log in
        Some (mode_extend mode s' a T (Sym n),Sym n,log')
      else None end end.

Lemma executing_is_read check s a T n log :
  mode_read_step Executing check s a T n log = read_step check s a T n log.
Proof. reflexivity. Qed.
Lemma mode_check_freeze mode s a T log : freeze (fst (mode_check mode s a T log)) = freeze s.
Proof. destruct mode; reflexivity. Qed.
Lemma mode_extend_sound pred nl rho mode s w a T t :
  models pred nl rho s w -> models_cell rho (wmem w) (wperm w) (Cell a T (Some t)) ->
  models pred nl rho (mode_extend mode s a T t) w.
Proof. destruct mode; simpl; auto using add_optimistic_sound. Qed.
Lemma mode_read_log_extends mode check s a T n log s' t log' :
  mode_read_step mode check s a T n log = Some (s',t,log') ->
  forall v, In v log -> In v log'.
Proof.
  unfold mode_read_step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s)));
    [intro E; inversion E; subst; auto|].
  destruct (lookup check (pi (freeze s)) a T (hopt (freeze s)));
    [intro E; inversion E; subst; auto|].
  destruct (isHybrid (freeze s)); [|discriminate].
  destruct mode; simpl; intro E; inversion E; subst; simpl; auto.
Qed.
Theorem consuming_freeze_unchanged check s a T n log s' t log' :
  mode_read_step Consuming check s a T n log = Some (s',t,log') -> freeze s' = freeze s.
Proof.
  unfold mode_read_step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s)));
    [intro E; inversion E; reflexivity|].
  destruct (lookup check (pi (freeze s)) a T (hopt (freeze s)));
    [intro E; inversion E; reflexivity|].
  destruct (isHybrid (freeze s)); [intro E; inversion E; reflexivity|discriminate].
Qed.
Theorem producing_log_unchanged check s a T n log s' t log' :
  mode_read_step Producing check s a T n log = Some (s',t,log') -> log' = log /\ vcs s' = vcs s.
Proof.
  unfold mode_read_step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s)));
    [intro E; inversion E; auto|].
  destruct (lookup check (pi (freeze s)) a T (hopt (freeze s)));
    [intro E; inversion E; auto|].
  destruct (isHybrid (freeze s)); [intro E; inversion E; auto|discriminate].
Qed.

Theorem mode_read_bounded mode check s a T n log s' t log' :
  bounded_state n s -> below n (term_vars a) ->
  mode_read_step mode check s a T n log = Some (s',t,log') ->
  bounded_state (S n) s' /\ below (S n) (term_vars t).
Proof.
  intros Bs Ba Step; unfold mode_read_step in Step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s))) eqn:Hh.
  - inversion Step; subst; split.
    + eapply below_mono with (n := n); [lia|exact Bs].
    + eapply below_mono with (n := n); [lia|]. eapply bound_lookup; [apply bound_h; exact Bs|exact Hh].
  - destruct (lookup check (pi (freeze s)) a T (hopt (freeze s))) eqn:Ho.
    + inversion Step; subst; split.
      * eapply below_mono with (n := n); [lia|exact Bs].
      * eapply below_mono with (n := n); [lia|]. eapply bound_lookup; [apply bound_hopt; exact Bs|exact Ho].
    + destruct (isHybrid (freeze s)); [|discriminate].
      assert (below (S n) (term_vars (Sym n))) as Bn by (intros x [<-|[]]; lia).
      destruct mode; inversion Step; subst; split; auto;
        try (apply bound_add_optimistic; [eapply below_mono with (n := n); [lia|exact Bs]|
          eapply below_mono with (n := n); [lia|exact Ba]|exact Bn]);
        eapply below_mono with (n := n); [lia|exact Bs].
Qed.

Theorem mode_read_sound pred nl rho mode check s w a T n log s' t log' :
  symcheck_sound check -> models pred nl rho s w ->
  bounded_state n s -> below n (term_vars a) ->
  (mode = Producing -> read_access a T rho w) ->
  mode_read_step mode check s a T n log = Some (s',t,log') -> log_valid pred nl log' ->
  exists rho', agrees_below n rho rho' /\ models pred nl rho' s' w /\
    models_cell rho' (wmem w) (wperm w) (Cell a T (Some t)).
Proof.
  intros Sound Model Bs Ba Framed Step Valid; unfold mode_read_step in Step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s))) as [u|] eqn:Hh.
  - inversion Step; subst; exists rho; split; [intros y _; reflexivity|].
    split; [exact Model|]. eapply lookup_sound with (hs := h (freeze s'));
      [exact Sound|exact Model|intros r Hin; auto|exact Hh].
  - destruct (lookup check (pi (freeze s)) a T (hopt (freeze s))) as [u|] eqn:Ho.
    + inversion Step; subst; exists rho; split; [intros y _; reflexivity|].
      split; [exact Model|]. eapply lookup_sound with (hs := hopt (freeze s'));
        [exact Sound|exact Model|intros r Hin; auto|exact Ho].
    + destruct (isHybrid (freeze s)); [|discriminate].
      assert (read_access a T rho w) as Access.
      { destruct mode.
        - inversion Step; subst. exact (@addcheck_log_requires_frozen_goal pred nl s 0
            (read_access a T) log Valid rho w Model).
        - apply Framed; reflexivity.
        - inversion Step; subst. exact (@addcheck_log_requires_frozen_goal pred nl s 0
            (read_access a T) log Valid rho w Model). }
      destruct Access as [Own [Nonzero [v Value]]].
      exists (assign_symbol rho n v).
      assert (agrees_below n rho (assign_symbol rho n v)) as Agree.
      { intros y Hy; unfold assign_symbol; destruct (Nat.eq_dec y n); subst; [lia|reflexivity]. }
      assert (denote (assign_symbol rho n v) a = denote rho a) as Ea.
      { symmetry; apply term_agree; intros y Hin; symmetry; apply Agree; apply Ba; auto. }
      assert (denote (assign_symbol rho n v) (Sym n) = v) as Ev.
      { simpl; unfold assign_symbol; destruct (Nat.eq_dec n n); congruence. }
      assert (models_cell (assign_symbol rho n v) (wmem w) (wperm w)
        (Cell a T (Some (Sym n)))) as Cell.
      { unfold models_cell, addr; cbn [address contents ctype]; rewrite Ea,Ev; auto. }
      assert (models pred nl (assign_symbol rho n v) s w) as Old.
      { apply fresh_preserves_full_snapshot; [apply below_no_self; exact Bs|exact Model]. }
      destruct mode; inversion Step; subst.
      * split; [exact Agree|]. split; [apply add_optimistic_sound; assumption|exact Cell].
      * split; [exact Agree|]. split; [apply add_optimistic_sound; assumption|exact Cell].
      * split; [exact Agree|]. split; [exact Old|exact Cell].
Qed.
