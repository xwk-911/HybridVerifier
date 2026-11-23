From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState.
Import ListNotations.
Set Implicit Arguments.

Definition symcheck := list sprop -> sprop -> bool.
Definition symcheck_sound (check : symcheck) := forall ps P,
  check ps P = true -> forall rho, Forall (fun F => prop_meaning F rho) ps -> prop_meaning P rho.

Fixpoint lookup (check : symcheck) ps a T (hs : list resource) : option term :=
  match hs with
  | [] => None
  | Storage (Cell b U (Some v)) :: rest =>
      if Nat.eqb T U && check ps (sprop_eq a b) then Some v else lookup check ps a T rest
  | _ :: rest => lookup check ps a T rest
  end.
Lemma lookup_witness check ps a T hs t : lookup check ps a T hs = Some t ->
  exists b, In (Storage (Cell b T (Some t))) hs /\ check ps (sprop_eq a b) = true.
Proof.
  induction hs as [|r hs IH]; simpl; intro H; [discriminate|].
  destruct r as [[b U [v|]]|id args]; simpl in H.
  - destruct (Nat.eqb T U && check ps (sprop_eq a b)) eqn:E.
    + apply andb_true_iff in E as [Ty Eq]. apply Nat.eqb_eq in Ty; subst U.
      inversion H; subst v; exists b; auto.
    + destruct (IH H) as [d [Hin Checked]]; exists d; auto.
  - destruct (IH H) as [d [Hin Checked]]; exists d; auto.
  - destruct (IH H) as [d [Hin Checked]]; exists d; auto.
Qed.
Lemma lookup_sound pred nl rho s w check a T t hs :
  symcheck_sound check -> snapshot_models pred nl rho s w ->
  (forall r, In r hs -> In r (h s) \/ In r (hopt s)) ->
  lookup check (pi s) a T hs = Some t ->
  models_cell rho (wmem w) (wperm w) (Cell a T (Some t)).
Proof.
  intros Sound Model Sub Found.
  destruct (@lookup_witness check (pi s) a T hs t Found) as [b [Hin Checked]].
  pose proof (@snapshot_resource_holds pred nl rho s w _ Model (Sub _ Hin)) as Resource.
  pose proof (@storage_holds_cell pred rho w _ Resource) as Cell.
  destruct Model as [_ [_ [_ [Path _]]]].
  pose proof (Sound _ _ Checked rho Path) as Eq.
  simpl in Eq. unfold models_cell, addr in *; simpl in *.
  now rewrite Eq.
Qed.

Definition read_access a T rho w :=
  wperm w (denote rho a) /\ denote rho a <> 0 /\
  exists v, wmem w (denote rho a) = Some (T,Some v).

(* x comes from the fresh-name supply, threaded by the future expression
   evaluator. It is not chosen from eta emptiness or reused after eval-c. *)
Definition read_step (check : symcheck) s a T x log : option (state * term * list hybrid_vc) :=
  match lookup check (pi (freeze s)) a T (h (freeze s)) with
  | Some t => Some (s,t,log)
  | None => match lookup check (pi (freeze s)) a T (hopt (freeze s)) with
    | Some t => Some (s,t,log)
    | None => if isHybrid (freeze s) then
        let '(s',log') := addcheck s 0 (read_access a T) log in
        Some (add_optimistic s' a T (Sym x),Sym x,log')
      else None
    end
  end.
Definition read {R : Type} check s a T x log (Q : state -> term -> list hybrid_vc -> R)
  (failure : list hybrid_vc -> R) : R :=
  match read_step check s a T x log with
  | Some (s',t,log') => Q s' t log'
  | None => failure log
  end.

Lemma read_step_log_extends check s a T x log s' t log' :
  read_step check s a T x log = Some (s',t,log') -> forall v, In v log -> In v log'.
Proof.
  unfold read_step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s))).
  - intro E; inversion E; subst; auto.
  - destruct (lookup check (pi (freeze s)) a T (hopt (freeze s))).
    + intro E; inversion E; subst; auto.
    + destruct (isHybrid (freeze s)); simpl; intro E; [|discriminate].
      inversion E; subst; intros v Hin; simpl; auto.
Qed.

(* The full-state theorem mirrors the paper's eval lemma: output valuation
   extends the old valuation on the old state's support; concrete memory and
   ownership do not change. Permission is obtained from a frozen-premise VC. *)
Theorem read_step_sound pred nl rho s w check a T x log s' t log' :
  symcheck_sound check -> models pred nl rho s w ->
  ~ In x (snapshot_vars (freeze s) ++ term_vars a) ->
  read_step check s a T x log = Some (s',t,log') -> log_valid pred nl log' ->
  exists rho', agree_on (snapshot_vars (freeze s) ++ term_vars a) rho rho' /\
    models pred nl rho' s' w /\
    models_cell rho' (wmem w) (wperm w) (Cell a T (Some t)).
Proof.
  intros Sound Model Fresh Step Valid.
  unfold read_step in Step.
  destruct (lookup check (pi (freeze s)) a T (h (freeze s))) as [u|] eqn:Hh.
  - inversion Step; subst; exists rho; split; [intros y _; reflexivity|].
    split; [exact Model|]. eapply lookup_sound with (hs := h (freeze s'));
      [exact Sound|exact Model|intros r Hin; auto|exact Hh].
  - destruct (lookup check (pi (freeze s)) a T (hopt (freeze s))) as [u|] eqn:Ho.
    + inversion Step; subst; exists rho; split; [intros y _; reflexivity|].
      split; [exact Model|]. eapply lookup_sound with (hs := hopt (freeze s'));
        [exact Sound|exact Model|intros r Hin; auto|exact Ho].
    + destruct (isHybrid (freeze s)) eqn:Hybrid; [|discriminate].
      inversion Step; subst; clear Step.
      assert (read_access a T rho w) as Access.
      { exact (@addcheck_log_requires_frozen_goal pred nl s 0 (read_access a T) log Valid rho w Model). }
      destruct Access as [Own [Nonzero [v Value]]].
      exists (assign_symbol rho x v).
      assert (agree_on (snapshot_vars (freeze s) ++ term_vars a) rho (assign_symbol rho x v)) as Agree.
      { intros y Hin; unfold assign_symbol; destruct (Nat.eq_dec y x); subst; congruence. }
      assert (denote (assign_symbol rho x v) a = denote rho a) as Ea.
      { symmetry; apply term_agree. intros y Hin; apply Agree; apply in_or_app; auto. }
      assert (denote (assign_symbol rho x v) (Sym x) = v) as Ev.
      { simpl; unfold assign_symbol; destruct (Nat.eq_dec x x); congruence. }
      assert (models_cell (assign_symbol rho x v) (wmem w) (wperm w)
        (Cell a T (Some (Sym x)))) as Cell.
      { unfold models_cell, addr; cbn [address contents ctype]; rewrite Ea, Ev; auto. }
      split; [exact Agree|]. split; [|exact Cell].
      apply add_optimistic_sound; auto.
      unfold models; simpl.
      apply fresh_preserves_full_snapshot; auto.
      intro Hin; apply Fresh; apply in_or_app; auto.
Qed.

(* Genuine CPS packaging: the continuation is abstract; it is not assumed to
   implement sound execution. This lemma shows the read invokes it only with
   a correctly modeled result, provided the accumulated obligations are valid. *)
Theorem read_cps_sound pred nl rho s w check a T x log
  (Q : state -> term -> list hybrid_vc -> Prop) :
  symcheck_sound check -> models pred nl rho s w ->
  ~ In x (snapshot_vars (freeze s) ++ term_vars a) ->
  read_step check s a T x log <> None ->
  (forall s' t log', read_step check s a T x log = Some (s',t,log') -> log_valid pred nl log') ->
  (forall rho' s' t log',
    agree_on (snapshot_vars (freeze s) ++ term_vars a) rho rho' ->
    models pred nl rho' s' w ->
    models_cell rho' (wmem w) (wperm w) (Cell a T (Some t)) -> Q s' t log') ->
  read check s a T x log Q (fun _ => False).
Proof.
  intros Sound Model Fresh Success Checks Cont.
  unfold read. destruct (read_step check s a T x log) as [[[s' t] log']|] eqn:E; [|contradiction].
  destruct (@read_step_sound pred nl rho s w check a T x log s' t log'
    Sound Model Fresh E (Checks _ _ _ eq_refl)) as [rho' [Agree [M C]]].
  eapply Cont; eauto.
Qed.
