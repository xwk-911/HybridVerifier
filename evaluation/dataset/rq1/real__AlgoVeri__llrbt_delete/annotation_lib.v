From AUXLib Require Import ListLib.
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export heap_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Fixpoint HasIndex (t : Tree) (i : Z) : Prop :=
  match t with
  | Empty => False
  | Node j _ _ l r => i = j \/ HasIndex l i \/ HasIndex r i
  end.
Definition Readable (t : Tree) (i : Z) : Prop := i < 0 \/ HasIndex t i.
Fixpoint Indices (t : Tree) : list Z :=
  match t with Empty => [] | Node i _ _ l r => i :: (Indices l ++ Indices r) end.
Fixpoint IndexTree (t : Tree) (i : Z) : Tree :=
  match t with
  | Empty => Empty
  | Node j _ _ l r =>
      if Z.eqb i j then t
      else if in_dec Z.eq_dec i (map (fun x => x) (Indices l)) then IndexTree l i
      else IndexTree r i
  end.

Definition RedAt (t : Tree) (i : Z) : Z :=
  if Z.ltb i 0 then 0 else if IsRed (IndexTree t i) then 1 else 0.
Definition LeftAt (t : Tree) (i : Z) : Z :=
  if Z.ltb i 0 then -1 else Root (Left (IndexTree t i)).

(* The unchanged ancestors and sibling subtrees around a focused subtree. *)
Fixpoint TreeFrame (nodes : Z) (whole focus : Tree) : Assertion :=
  match whole with
  | Empty => “focus = Empty” && emp
  | Node i k c l r =>
      (“focus = whole” && emp) ||
      (“0 <= i /\ i <= 2147483647 /\ -2147483648 <= k <= 2147483647 /\ 0 <= c <= 1” && (NodeFields nodes i k c (Root l) (Root r) **
       TreeFrame nodes l focus ** HeapTree nodes r)) ||
      (“0 <= i /\ i <= 2147483647 /\ -2147483648 <= k <= 2147483647 /\ 0 <= c <= 1” && (NodeFields nodes i k c (Root l) (Root r) **
       HeapTree nodes l ** TreeFrame nodes r focus))
  end.
Definition ReadRest (nodes : Z) (whole : Tree) (i : Z) : Assertion :=
  “0 <= Root (IndexTree whole i) /\ Root (IndexTree whole i) <= 2147483647 /\ -2147483648 <= Value (IndexTree whole i) <= 2147483647 /\ 0 <= Color (IndexTree whole i) <= 1” && (TreeFrame nodes whole (IndexTree whole i) **
  HeapTree nodes (Left (IndexTree whole i)) **
  HeapTree nodes (Right (IndexTree whole i))).
Definition MinValueRest (nodes : Z) (t : Tree) : Assertion :=
  let m := MinNode t in
  “0 <= Root m /\ Root m <= 2147483647 /\ -2147483648 <= Value m <= 2147483647 /\ 0 <= Color m <= 1” && (TreeFrame nodes t m **
  &(((nodes + Root m * sizeof("RBNode"))) # "RBNode" ->ₛ "red") # Int |-> Color m **
  &(((nodes + Root m * sizeof("RBNode"))) # "RBNode" ->ₛ "left") # Int |-> Root (Left m) **
  &(((nodes + Root m * sizeof("RBNode"))) # "RBNode" ->ₛ "right") # Int |-> Root (Right m) **
  HeapTree nodes (Left m) ** HeapTree nodes (Right m)).
Definition FixFirst (t : Tree) : Tree :=
  if andb (IsRed (Right t)) (negb (IsRed (Left t))) then RotateLeft t else t.
Definition FixSecond (t : Tree) : Tree :=
  let u := FixFirst t in
  if andb (IsRed (Left u)) (IsRed (Left (Left u))) then RotateRight u else u.
Definition MinShift (t : Tree) : Tree :=
  if andb (negb (IsRed (Left t))) (negb (IsRed (Left (Left t))))
  then MoveRedLeft t else t.
Definition DeleteMinCore (t : Tree) : Tree := DeleteMinFuel (S (Size t)) t.
Definition DeleteCore (t : Tree) (v : Z) : Tree := DeleteFuel (S (Size t)) t v.

Definition BuildInsert (keys : list Z) (i : Z) : Tree :=
  let t := Build (sublist 0 i keys) in Insert t (Znth i keys 0) (Count t).
