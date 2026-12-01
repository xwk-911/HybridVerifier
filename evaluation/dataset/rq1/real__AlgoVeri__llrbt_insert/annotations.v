Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Export helper_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition RedAt (t:Tree) (index:Z) : Z :=
 if Z.ltb index 0 then 0 else
 if Z.eqb (if Z.eqb index (Root t) then Color t else Color (Left t)) 0
 then 0 else 1.
Fixpoint RedFrame (nodes:Z) (t:Tree) (index:Z) : Assertion :=
 match t with
 | Empty => emp
 | Node i k c l r =>
   if Z.eqb index i then
     &(((nodes+i*sizeof("RBNode"))) # "RBNode" ->ₛ "val") # Int |-> k **
     &(((nodes+i*sizeof("RBNode"))) # "RBNode" ->ₛ "left") # Int |-> Root l **
     &(((nodes+i*sizeof("RBNode"))) # "RBNode" ->ₛ "right") # Int |-> Root r **
     HeapTree nodes l ** HeapTree nodes r
   else NodeFields nodes i k c (Root l) (Root r) **
        RedFrame nodes l index ** HeapTree nodes r
 end.
Definition LeftStage (t:Tree) : Tree :=
 if andb (IsRed (Right t)) (negb (IsRed (Left t)))
 then RotateLeft t else t.
Definition RightStage (t:Tree) : Tree :=
 let first := LeftStage t in
 if andb (IsRed (Left first)) (IsRed (Left (Left first)))
 then RotateRight first else first.
Definition Descend (t:Tree) (x fresh:Z) : Tree :=
 match t with
 | Empty => Node fresh x 1 Empty Empty
 | Node i k c l r =>
   if Z.ltb x k then Node i k c (Insert l x fresh) r
   else if Z.ltb k x then Node i k c l (Insert r x fresh)
   else t
 end.

Definition PeekColor (t:Tree) (index:Z) : Z :=
 if Z.eqb index (Root t) then Color t else Color (Left t).

Definition Key (t:Tree) : Z := match t with Empty => 0 | Node _ k _ _ _ => k end.

Definition Focus (t:Tree) (focus:Z) : Tree := if Z.eqb focus 0 then t else Left t.
