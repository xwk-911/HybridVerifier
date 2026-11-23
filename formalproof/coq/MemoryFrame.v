From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume StorageConsume ResourceProduction.
Import ListNotations.
Set Implicit Arguments.

Definition memory_agrees (p : permission) (m m' : memory) := forall a, p a -> m a = m' a.
Definition assertion_local (F : SL) := forall m m' p, memory_agrees p m m' -> F m p -> F m' p.
Definition predicates_local (pred : pred_interpretation) := forall id args, assertion_local (pred id args).
Lemma emp_local : assertion_local emp.
Proof. intros m m' p A E; exact E. Qed.
Lemma pure_local P : assertion_local (pure P).
Proof. intros m m' p A E; exact E. Qed.
Lemma data_at_local a T v : assertion_local (data_at a T v).
Proof.
  intros m m' p Agree [N [Value Own]]; split; [exact N|]. split; [|exact Own].
  rewrite <- Agree; [exact Value|apply Own; reflexivity].
Qed.
Lemma undef_data_at_local a T : assertion_local (undef_data_at a T).
Proof.
  intros m m' p Agree [N [[v Value] Own]]; split; [exact N|]. split; [|exact Own].
  exists v; rewrite <- Agree; [exact Value|apply Own; reflexivity].
Qed.
Lemma sep_local F G : assertion_local F -> assertion_local G -> assertion_local (sep F G).
Proof.
  intros LF LG m m' p Agree [pf [pg [D [J [HF HG]]]]].
  exists pf,pg; split; [exact D|]. split; [exact J|]. split.
  - apply (LF m m'); [intros a H; apply Agree,J; auto|exact HF].
  - apply (LG m m'); [intros a H; apply Agree,J; auto|exact HG].
Qed.
Lemma or_local F G : assertion_local F -> assertion_local G -> assertion_local (sl_or F G).
Proof. intros LF LG m m' p A [H|H]; [left; eapply LF|right; eapply LG]; eauto. Qed.
Lemma exists_local {X : Type} (F : X -> SL) : (forall x, assertion_local (F x)) -> assertion_local (sl_exists F).
Proof. intros Local m m' p A [x H]; exists x; eapply Local; eauto. Qed.
Lemma resource_local pred rho r : predicates_local pred -> assertion_local (resource_meaning pred rho r).
Proof.
  intro Local; destruct r as [[a T [v|]]|id ts]; cbn;
    auto using data_at_local,undef_data_at_local.
Qed.
Lemma heap_local pred rho hs : predicates_local pred -> assertion_local (heap_meaning pred rho hs).
Proof. intro Local; induction hs; cbn; auto using emp_local,sep_local,resource_local. Qed.
Definition written_world w a T v := World (write (wmem w) a T v) (wperm w) (wenv w).
Inductive concrete_write : world -> nat -> nat -> nat -> world -> Prop :=
  | Concrete_write w a T v old : wperm w a -> a <> 0 -> wmem w a = Some (T,old) ->
      concrete_write w a T v (written_world w a T v).
Lemma write_away m a T v p : (forall b, p b -> b <> a) -> memory_agrees p m (write m a T v).
Proof.
  intros Not b H; unfold write; destruct (Nat.eq_dec b a); [exfalso; apply (Not b H); assumption|reflexivity].
Qed.
Lemma holds_after_write F w a T v : assertion_local F ->
  holds_in F (World (wmem w) (without (wperm w) a) (wenv w)) -> holds_in F (written_world w a T v).
Proof.
  intros Local [p [Sub H]]. exists p; split.
  - intros b Hb; exact (proj1 (Sub b Hb)).
  - apply (Local (wmem w)); [apply write_away; intros b Hb; exact (proj2 (Sub b Hb))|exact H].
Qed.
Theorem residual_write_frame pred rho s w a T v : predicates_local pred ->
  symbolic_models pred rho s (World (wmem w) (without (wperm w) a) (wenv w)) ->
  symbolic_models pred rho s (written_world w a T v).
Proof.
  intros Local [H [O [G P]]]; split.
  - apply holds_after_write; [apply heap_local; exact Local|exact H].
  - split; [|auto]. apply Forall_forall; intros r Member.
    apply Forall_forall with (x:=r) in O; [|exact Member].
    apply holds_after_write; [apply resource_local; exact Local|exact O].
Qed.

(* The source produce following consume occurs before NL update. It therefore
   reconstructs the SYMBOLIC relation, without treating stale NL as true. *)
Theorem produce_written_cell pred rho s w a T v : predicates_local pred ->
  symbolic_models pred rho (freeze s)
    (World (wmem w) (without (wperm w) (denote rho a)) (wenv w)) ->
  wperm w (denote rho a) -> denote rho a <> 0 ->
  symbolic_models pred rho (freeze (produce_chunk s (Storage (Cell a T (Some v)))))
    (written_world w (denote rho a) T (denote rho v)).
Proof.
  intros Local Frame Own Nonzero.
  pose proof Frame as [[po [Sub Heap]] _].
  pose proof (@residual_write_frame pred rho (freeze s) w (denote rho a) T (denote rho v) Local Frame)
    as [_ [O [G P]]].
  assert (heap_meaning pred rho (h (freeze s)) (write (wmem w) (denote rho a) T (denote rho v)) po) as Heap'.
  { apply (@heap_local pred rho (h (freeze s)) Local (wmem w));
      [apply write_away; intros b Hb; exact (proj2 (Sub b Hb))|exact Heap]. }
  split.
  - exists (union_perm (fun b => b=denote rho a) po); split.
    + intros b [->|Hb]; [exact Own|exact (proj1 (Sub b Hb))].
    + exists (fun b => b=denote rho a),po; split.
      * intros b -> Hb; exact (proj2 (Sub _ Hb) eq_refl).
      * split; [intro b; reflexivity|]. split; [|exact Heap'].
        split; [exact Nonzero|]. split.
        -- cbn; unfold write; destruct (Nat.eq_dec (denote rho a) (denote rho a)); congruence.
        -- intro b; reflexivity.
  - split; [exact O|]. split; assumption.
Qed.
