From Coq Require Import List Arith.
From HybridQCP Require Import Memory.
Set Implicit Arguments.

(* Exact separating assertions over a concrete memory and an owned footprint.
   H? is a conjunction of cache facts, never a second separating partition. *)
Definition SL := memory -> permission -> Prop.
Definition empty (p : permission) := forall a, ~ p a.
Definition disjoint (p q : permission) := forall a, p a -> q a -> False.
Definition joins (p q r : permission) := forall a, r a <-> p a \/ q a.
Definition emp : SL := fun _ p => empty p.
Definition pure (P : Prop) : SL := fun _ p => P /\ empty p.
Definition data_at a T v : SL := fun m p =>
  a <> 0 /\ m a = Some (T,Some v) /\ forall b, p b <-> b = a.
Definition undef_data_at a T : SL := fun m p =>
  a <> 0 /\ (exists v, m a = Some (T,v)) /\ forall b, p b <-> b = a.
Definition sep (P Q : SL) : SL := fun m p => exists p1 p2,
  disjoint p1 p2 /\ joins p1 p2 p /\ P m p1 /\ Q m p2.
Definition sl_or (P Q : SL) : SL := fun m p => P m p \/ Q m p.
Definition sl_exists {A : Type} (P : A -> SL) : SL := fun m p => exists a, P a m p.
Definition sl_entails (P Q : SL) := forall m p, P m p -> Q m p.
(* NL uses logical conjunction on the same concrete state; it does not assert
   separation between its description and the symbolic portion. *)
Definition hybrid (NL phi : SL) : SL := fun m p => NL m p /\ phi m p.

Theorem initialized_implies_permission a T v :
  sl_entails (data_at a T v) (undef_data_at a T).
Proof. unfold sl_entails, data_at, undef_data_at; intros m p [N [V H]]; eauto. Qed.

Theorem distinct_separating_cells a b T U v w m p :
  sep (data_at a T v) (data_at b U w) m p -> a <> b.
Proof.
  intros [p1 [p2 [D [_ [[_ [_ P]] [_ [_ Q]]]]]]] E.
  apply (D a); [apply P; reflexivity|apply Q; exact E].
Qed.

(* Consume transfers the consumed footprint. Produce recombines it with the
   frame; neither operation is a mutation of the concrete memory. *)
Theorem consume_cell_frame a T v R m p :
  sep (data_at a T v) R m p ->
  exists pc pr, data_at a T v m pc /\ R m pr /\
    disjoint pc pr /\ joins pc pr p /\ (forall b, pr b -> b <> a).
Proof.
  intros [pc [pr [D [J [C Rholds]]]]]. exists pc, pr.
  split; [exact C|]. split; [exact Rholds|].
  split; [exact D|]. split; [exact J|]. intros b Hb E; subst b.
  apply (D a); auto. destruct C as [_ [_ C]]. apply C; reflexivity.
Qed.
Theorem produce_frame P R m pc pr p :
  disjoint pc pr -> joins pc pr p -> P m pc -> R m pr -> sep P R m p.
Proof. intros; exists pc,pr; auto. Qed.

Theorem consume_pure_frame P R m p : sep (pure P) R m p -> P.
Proof. intros [pc [pr [_ [_ [[H _] _]]]]]; exact H. Qed.

(* This is an obligation on the interpretation of retained NL, not a claim
   that every NL description is stable under removal of ownership. *)
Definition ownership a : SL := fun _ p => p a.
Definition permission_insensitive (N : SL) :=
  forall m p q, N m p -> N m q.
Theorem retained_nl_if_permission_insensitive N m p a :
  permission_insensitive N -> N m p -> N m (without p a).
Proof. intros H; apply H. Qed.
Theorem ownership_nl_cannot_survive_consumption a m p :
  ownership a m p -> ~ ownership a m (without p a).
Proof. unfold ownership, without; intros _ [H N]; exact (N eq_refl). Qed.
