Require Import Coq.ZArith.ZArith Coq.Lists.List String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import naive_C_Rules.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* A segment owns both payload fields and the link, excluding its endpoint. *)
Fixpoint pair_seg (head stop : Z) (xs ys : list Z) : Assertion :=
  match xs, ys with
  | [], [] => “ head = stop ” && emp
  | a :: us, b :: vs => “ head <> 0 ” && EX next : Z,
      &(head # "elem" ->ₛ "a") # Int |-> a **
      &(head # "elem" ->ₛ "b") # Int |-> b **
      &(head # "elem" ->ₛ "next") # Ptr |-> next **
      pair_seg next stop us vs
  | _, _ => “ False ” && emp
  end.

(* The final live node is tail. For an empty chain tail may be stale. *)
Fixpoint fifo_chain (head tail : Z) (xs ys : list Z) : Assertion :=
  match xs, ys with
  | [], [] => “ head = 0 ” && emp
  | a :: us, b :: vs =>
      “ head <> 0 /\ (us = [] -> head = tail) ” && EX next : Z,
      &(head # "elem" ->ₛ "a") # Int |-> a **
      &(head # "elem" ->ₛ "b") # Int |-> b **
      &(head # "elem" ->ₛ "next") # Ptr |-> next **
      fifo_chain next tail us vs
  | _, _ => “ False ” && emp
  end.

Definition fifo_rep (q : Z) (xs ys : list Z) : Assertion :=
  EX head tail : Z,
    &(q # "fifo" ->ₛ "head") # Ptr |-> head **
    &(q # "fifo" ->ₛ "tail") # Ptr |-> tail **
    fifo_chain head tail xs ys.
