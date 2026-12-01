Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From SetsClass Require Import SetsClass.
From FP Require Import SetsFixedpoints.
Require Import MonadLib.StateRelMonad.StateRelMonad.


Local Open Scope Z_scope.
Import SetsNotation.
Local Open Scope sets.
Import ListNotations.
Local Open Scope string.
Local Open Scope list.

Export MonadNotation.
Local Open Scope monad.

Require Export PVbench.Algorithms.sll_merge_sort.rocq.spec_lib.

Definition merge_body:
  list Z * list Z * list Z ->
  MONAD (CntOrBrk  (list Z * list Z * list Z) (list Z)) :=
  fun '(l1, l2, l3) =>
    match l1, l2 with 
    | nil, _ => return (by_break (l3 ++ l2))
    | _, nil => return (by_break (l3 ++ l1))
    | x :: l1', y :: l2' =>
        choice
          (test' (x <= y);; return (by_continue (l1', l2, l3 ++ x :: nil)))
          (test' (y <= x);; return (by_continue (l1, l2', l3 ++ y :: nil)))
  end.

  Definition merge_rel l l0 :=
    repeat_break merge_body (l, l0, nil).

  Definition merge_from_mid_rel l1 l2 l3 := 
    repeat_break merge_body (l1, l2, l3).

Definition reversepair : ((list Z) * (list Z)) -> MONAD ((list Z) * (list Z)) :=
  fun '(p,q) => return (q,p).

Definition split_rec_rel_f  (W : ((list Z) * (list Z) * (list Z)) ->  MONAD ((list Z) * (list Z))) 
                        : ((list Z) * (list Z) * (list Z)) -> MONAD ((list Z) * (list Z)) :=
  fun '(x, p, q) => match x with 
                    | nil => return (p, q)
                    | xh :: x' => x <- W (x', q,  xh::p) ;;
                                  reversepair x
                    end.

Definition split_rec_rel' : ((list Z) * (list Z) * (list Z)) -> MONAD ((list Z) * (list Z)) := 
  Lfix split_rec_rel_f.

Definition split_rec_rel l1 l2 l3: MONAD ((list Z) * (list Z)) := 
  split_rec_rel' (l1, l2, l3).

Definition split_rel x :=
  split_rec_rel' (x, nil, nil).

Definition mergesortrec_f  (W :  (list Z) -> MONAD (list Z) ) 
                      : ((list Z) -> MONAD (list Z)) :=
  fun x => '(p1, q1) <- split_rel x ;; 
                    match q1 with 
                    | nil => return p1
                    | _ :: _  =>  p2 <- W (p1) ;; 
                                  q2 <- W (q1) ;; 
                                  merge_rel p2 q2
                    end.

Definition mergesortrec := Lfix (mergesortrec_f).

Definition mergesortrec_loc0: ((list Z) * (list Z)) -> MONAD (list Z) :=
  fun x => match x with
           | (p1, q1) =>
                    match q1 with 
                    | nil => return p1
                    | _ :: _  =>  p2 <- mergesortrec p1 ;; 
                                  q2 <- mergesortrec q1 ;; 
                                  merge_rel p2 q2
                    end
           end.

Definition mergesortrec_loc1 q1: list Z -> MONAD (list Z) :=
  fun p2 => q2 <- mergesortrec q1 ;; 
            merge_rel p2 q2.

Definition mergesortrec_loc2 p2: list Z -> MONAD (list Z) :=
  fun q2 => merge_rel p2 q2.

Definition maketuple (x p :list Z): ((list Z) * (list Z)) := (x, p).
Definition applyf {A B: Type} (f: A -> B) (a: A) := f a.
