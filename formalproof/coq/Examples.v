From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions Control.
Import ListNotations.

(* A nontrivial reference-language example with a call, loop, and branch.
   This checks composition and loop safety, not source-to-CPS correspondence. *)
Definition decrement_body : @command nat :=
  Branch (fun n => Some (Nat.eqb n 1))
    (Primitive (fun _ => Some 0)) (Primitive (fun n => Some (Nat.pred n))).
Definition countdown : @command nat :=
  Seq (Call (fun n => Some (S n)) (fun _ => True) (fun n t => t = S n))
    (Loop (fun _ => True) (fun n => Some (negb (Nat.eqb n 0))) decrement_body).

Lemma countdown_contracts : contracts_ok countdown.
Proof. split; simpl; [intros n _; exists (S n); auto|auto]. Qed.
Lemma countdown_conditions : Forall valid (obligations countdown (fun n => n = 0)).
Proof.
  simpl. constructor.
  - intros n _; eexists; reflexivity.
  - constructor.
    + intros n _; unfold decrement_body; simpl.
      destruct (Nat.eqb n 1); exact I.
    + constructor.
      * intros n [_ H]. injection H as H.
        apply negb_false_iff in H. apply Nat.eqb_eq in H; exact H.
      * constructor.
Qed.
Theorem countdown_safe n fuel : result_ok (fun n => n = 0) (run fuel countdown n).
Proof.
  apply vcgen_sound; [exact countdown_contracts|exact countdown_conditions|].
  simpl; auto.
Qed.
Example countdown_result : run 20 countdown 3 = Some (Some 0).
Proof. reflexivity. Qed.

(* A stale optimistic chunk is demonstrably false after an aliasing write. *)
Definition m_one : memory := fun a => if Nat.eq_dec a 1 then Some (0,Some 7) else None.
Example old_cache_valid : models_cell (fun _ => 0) m_one (fun a => a = 1)
    (Cell (Lit 1) 0 (Some (Lit 7))).
Proof. unfold models_cell, addr, m_one; simpl; auto. Qed.
Example stale_cache_invalid : ~ models_cell (fun _ => 0)
    (write m_one 1 0 9) (fun a => a = 1) (Cell (Lit 1) 0 (Some (Lit 7))).
Proof. unfold models_cell, addr, write; simpl; intuition discriminate. Qed.
Example aliasing_caches_are_allowed : models_state (fun _ => 0) m_one (fun a => a = 1)
    [Cell (Lit 1) 0 (Some (Lit 7))]
    [Cell (Lit 1) 0 (Some (Lit 7)); Cell (Lit 1) 0 (Some (Lit 7))].
Proof.
  split; [constructor; [exact old_cache_valid|constructor]|]. split.
  - unfold separated; simpl; constructor; [simpl; tauto|constructor].
  - constructor; [exact old_cache_valid|]. constructor; [exact old_cache_valid|constructor].
Qed.

(* An unreachable-branch VC must not be justified from its own target. *)
Example circular_pure_check_is_invalid :
  ~ @valid nat (VC (fun _ => True) (fun _ => False)).
Proof. intro H; exact (H 0 I). Qed.
