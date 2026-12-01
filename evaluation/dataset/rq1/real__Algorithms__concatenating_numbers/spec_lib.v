From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
From SimpleC.SL Require Import Mem SeparationLogic ArrayLib Array2Lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.
Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import AUXLib.ListLib.
Require Import MaxMinLib.MaxMin.
Require Import Coq.ZArith.Zpow_facts.
(* Let higher-order C annotations pass Zlength directly to map. *)
Arguments Zlength {A}.

(** Decode the significant numeric digits of each fixed-width input row. *)
Definition DecimalRowValues (rows : list (list Z)) (lengths : list Z) : list Z :=
  map (fun row_length =>
    fold_left (fun value digit => 10 * value + digit)
      (sublist 0 (snd row_length) (fst row_length)) 0)
    (combine rows lengths).

Definition number_item : Type := (list Z * Z)%type.

Definition item_digits (x : number_item) : list Z :=
  sublist 0 (snd x) (fst x).

Definition paired_items (rows : list (list Z)) (lengths : list Z) :
  list number_item :=
  combine rows lengths.

Definition concatenate_items (items : list number_item) : list Z :=
  concat (map item_digits items).

Definition concatenate_rows (rows : list (list Z)) (lengths : list Z) :
  list Z :=
  concatenate_items (paired_items rows lengths).

Definition digit_lex_ge (xs ys : list Z) : Prop :=
  Zlength xs = Zlength ys /\
  (xs = ys \/
   exists k,
     0 <= k < Zlength xs /\
     (forall j, 0 <= j < k -> Znth j xs 0 = Znth j ys 0) /\
     Znth k ys 0 < Znth k xs 0).

(* The result is the greatest concatenation among all permutations of the
   input items.  Layout, capacities, digit bounds and sorting state are not
   part of this mathematical output relation. *)
Definition LargestConcatenation
    (rows : list (list Z)) (lens output : list Z) : Prop :=
  max_value_of_subset
    (fun xs ys => digit_lex_ge ys xs)
    (Permutation (paired_items rows lens))
    concatenate_items output.


(** Internal annotation vocabulary: significant digits, range sorting, and
    partially exchanged rows.  The public output relation above is unchanged. *)
Definition CNValid (rows : list (list Z)) (lens : list Z) (n w : Z) : Prop :=
  Zlength rows = n /\ Zlength lens = n /\
  Forall (fun row => Zlength row = w) rows /\
  (forall i, 0 <= i < n -> 1 <= Znth i lens 0 <= w) /\
  (forall i j, 0 <= i < n -> 0 <= j < Znth i lens 0 ->
     0 <= Znth j (Znth i rows nil) 0 <= 9).

Definition CNItem (rows : list (list Z)) (lens : list Z) (i : Z) : number_item :=
  (Znth i rows nil, Znth i lens 0).
Definition CNWord (rows : list (list Z)) (lens : list Z) (i : Z) : list Z :=
  item_digits (CNItem rows lens i).
Definition CNBefore (x y : list Z) : Prop := digit_lex_ge (x ++ y) (y ++ x).
Definition CNStrictBefore (x y : list Z) : Prop :=
  CNBefore x y /\ x ++ y <> y ++ x.

Definition CNRangePermutation (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi : Z) : Prop :=
  sublist 0 lo (paired_items r l) = sublist 0 lo (paired_items r0 l0) /\
  sublist (hi+1) (Zlength r) (paired_items r l) =
    sublist (hi+1) (Zlength r0) (paired_items r0 l0) /\
  Permutation (sublist lo (hi+1) (paired_items r0 l0))
              (sublist lo (hi+1) (paired_items r l)).
Definition CNSortedRange (r : list (list Z)) (l : list Z) (lo hi : Z) : Prop :=
  forall i j, lo <= i < j -> j <= hi -> CNBefore (CNWord r l i) (CNWord r l j).
Definition CNSortResult (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi : Z) : Prop :=
  CNRangePermutation r0 l0 r l lo hi /\ CNSortedRange r l lo hi /\
  sum l = sum l0.

Definition CNPartition (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi scan boundary : Z) : Prop :=
  CNRangePermutation r0 l0 r l lo hi /\ sum l = sum l0 /\
  CNItem r l hi = CNItem r0 l0 hi /\
  (forall k, lo <= k <= boundary ->
    CNStrictBefore (CNWord r l k) (CNWord r l hi)) /\
  (forall k, boundary < k < scan -> lo <= k ->
    CNBefore (CNWord r l hi) (CNWord r l k)).

Definition CNComparisonPrefix (r : list (list Z)) (l : list Z)
    (scan hi pos cmp : Z) : Prop :=
  let xs := CNWord r l scan ++ CNWord r l hi in
  let ys := CNWord r l hi ++ CNWord r l scan in
  (forall k, 0 <= k < pos -> Znth k xs 0 = Znth k ys 0) /\
  (cmp = 0 \/ (pos < Zlength xs /\ cmp = Znth pos xs 0 - Znth pos ys 0 /\ cmp <> 0)).
Definition CNComparison (r : list (list Z)) (l : list Z)
    (scan hi cmp : Z) : Prop :=
  (cmp > 0 -> CNStrictBefore (CNWord r l scan) (CNWord r l hi)) /\
  (cmp <= 0 -> CNBefore (CNWord r l hi) (CNWord r l scan)).

Definition CNSwapPrefix (r : list (list Z)) (a b col w : Z) : list (list Z) :=
  replace_Znth b
    (sublist 0 col (Znth a r nil) ++ sublist col w (Znth b r nil))
    (replace_Znth a
      (sublist 0 col (Znth b r nil) ++ sublist col w (Znth a r nil)) r).
Definition CNScanSwap (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi scan boundary col w : Z) : Prop :=
  exists before,
    CNValid before l (Zlength r0) w /\
    CNPartition r0 l0 before l lo hi scan (boundary-1) /\
    CNStrictBefore (CNWord before l scan) (CNWord before l hi) /\
    r = CNSwapPrefix before boundary scan col w.
Definition CNPivotSwap (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi pivot col w : Z) : Prop :=
  exists before,
    CNValid before l (Zlength r0) w /\
    CNPartition r0 l0 before l lo hi hi (pivot-1) /\
    r = CNSwapPrefix before pivot hi col w.

Definition CNOrderedPermutation (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) : Prop :=
  Permutation (paired_items r0 l0) (paired_items r l) /\
  CNSortedRange r l 0 (Zlength r - 1) /\ sum l = sum l0.
Definition CNCopyPrefix (r : list (list Z)) (l : list Z)
    (i j : Z) : list Z :=
  concatenate_rows (sublist 0 i r) (sublist 0 i l) ++
  sublist 0 j (Znth i r nil).

Definition CNDigit (r : list (list Z)) (l : list Z) (a b pos digit : Z) : Prop :=
  digit = Znth pos (CNWord r l a ++ CNWord r l b) 0.


(** Exact ownership of an array outside the one or two active swap cells. *)
Definition CNArrayExcept (p n : Z) (xs : list Z) (a b : Z) : Assertion :=
  if Z.eq_dec a b then
    (IntArray.seg p 0 a (sublist 0 a xs) **
     IntArray.seg p (a+1) n (sublist (a+1) n xs))%sac
  else
    (IntArray.seg p 0 a (sublist 0 a xs) **
     IntArray.seg p (a+1) b (sublist (a+1) b xs) **
     IntArray.seg p (b+1) n (sublist (b+1) n xs))%sac.


Definition CNPlacedPivot (r0 : list (list Z)) (l0 : list Z)
    (r : list (list Z)) (l : list Z) (lo hi pivot : Z) : Prop :=
  CNRangePermutation r0 l0 r l lo hi /\ sum l = sum l0 /\
  (forall k, lo <= k < pivot -> CNStrictBefore (CNWord r l k) (CNWord r l pivot)) /\
  (forall k, pivot < k <= hi -> CNBefore (CNWord r l pivot) (CNWord r l k)).
