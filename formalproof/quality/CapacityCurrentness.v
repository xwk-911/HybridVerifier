From Coq Require Import List Arith Lia ZArith.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame WriteCPS.
Import ListNotations.
Set Implicit Arguments.

(* A counterexample for the ordinary meaning of "the vector is full" in the
   archived real updater reply: the CURRENT size and capacity fields agree.
   Addresses 1 and 2 are distinct typed logical slots, not C byte offsets.
   Native layout/word-to-NL interpretation is not certified by this module. *)
Definition current_full (w : world) :=
  exists T size capacity,
    wmem w 1 = Some (T,Some size) /\
    wmem w 2 = Some (T,Some capacity) /\ size=capacity.
Definition full_before (capacity:nat) :=
  World (fun address => if Nat.eq_dec address 1 then Some (1,Some capacity)
         else if Nat.eq_dec address 2 then Some (1,Some capacity) else None)
    (fun _ => True) (fun _ => None).
Definition grown_after capacity := written_world (full_before capacity) 2 1 (2*capacity+1).

Theorem entry_fields_are_full capacity : current_full (full_before capacity).
Proof. exists 1,capacity,capacity; cbn; auto. Qed.

Theorem growth_assignment_is_a_concrete_write capacity :
  concrete_write (full_before capacity) 2 1 (2*capacity+1) (grown_after capacity).
Proof. unfold grown_after; eapply Concrete_write; cbn; auto. Qed.

Theorem current_full_is_false_after_growth capacity : ~ current_full (grown_after capacity).
Proof.
  intros [T [size [cap [Size [Cap Equal]]]]].
  unfold grown_after,written_world,write,full_before in Size,Cap; cbn in Size,Cap.
  inversion Size; inversion Cap; subst; lia.
Qed.

Theorem concrete_archived_bounds :
  (4<=4 /\ 4<=2147483647 /\ 2*4+1=9 /\ (2*4+1)*4<=4294967295 /\ 4<>9)%Z.
Proof. repeat split; lia. Qed.

Definition full_clause := NLAtom 0 [].
Definition full_interpretation : nl_interpretation := fun _ _ w => current_full w.
Definition empty_predicate : pred_interpretation := fun _ _ => emp.
Definition only_full := State (Snapshot true [full_clause] [] [] [] []) [].
Definition no_nl := State (Snapshot true [] [] [] [] []) [].

Lemma before_models_full capacity rho :
  models empty_predicate full_interpretation rho only_full (full_before capacity).
Proof.
  unfold models,snapshot_models,only_full; cbn.
  split.
  - exists (fun _ => False); unfold subperm,emp,empty; firstorder.
  - split; [constructor|]. split; [constructor|]. split; [constructor|].
    constructor; [apply entry_fields_are_full|constructor].
Qed.

Lemma post_symbolic_model capacity rho :
  symbolic_models empty_predicate rho (freeze no_nl) (grown_after capacity).
Proof.
  unfold symbolic_models,no_nl; cbn.
  split.
  - exists (fun _ => False); unfold subperm,emp,empty; firstorder.
  - split; [constructor|]. split; constructor.
Qed.

Definition stale_full_updater : write_updater := fun _ _ _ _ => [full_clause].
Theorem archived_current_full_behavior_is_not_a_sound_write_updater :
  ~ write_updater_sound empty_predicate full_interpretation stale_full_updater.
Proof.
  intro Sound.
  pose proof (Sound 0 only_full (WriteEvent 269 (Lit 2) 1 (Lit 9)) no_nl
    (fun _=>0) (full_before 4) (grown_after 4)
    (before_models_full 4 (fun _=>0)) (growth_assignment_is_a_concrete_write 4)
    (post_symbolic_model 4 (fun _=>0))) as Clauses.
  inversion Clauses as [|clause rest Full Tail]; subst.
  exact (@current_full_is_false_after_growth 4 Full).
Qed.

Print Assumptions entry_fields_are_full.
Print Assumptions growth_assignment_is_a_concrete_write.
Print Assumptions current_full_is_false_after_growth.
Print Assumptions concrete_archived_bounds.
Print Assumptions before_models_full.
Print Assumptions post_symbolic_model.
Print Assumptions archived_current_full_behavior_is_not_a_sound_write_updater.
