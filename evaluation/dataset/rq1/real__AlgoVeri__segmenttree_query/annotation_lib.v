Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Require Export PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UnusedNode (nodes id : Z) : Assertion :=
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "low") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "high") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "val") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "left") # Int |->_ **
 &(((nodes+id*sizeof("SegmentNode"))) # "SegmentNode" ->ₛ "right") # Int |->_ .
Fixpoint UnusedNodesN (nodes first : Z) (count : nat) : Assertion :=
 match count with
 | O => emp
 | S n => UnusedNode nodes first ** UnusedNodesN nodes (first+1) n
 end.
Definition NodePool (nodes first limit : Z) : Assertion :=
 “0 <= first /\ first <= limit /\ limit <= 2147483647” &&
 UnusedNodesN nodes first (Z.to_nat (limit-first)).
Definition SourceValues (xs : list Z) : Prop :=
 forall k, 0 <= k < Zlength xs -> 0 <= Znth k xs 0 <= 2147483647.
Definition Built (t : Tree) (xs : list Z) (first lo hi : Z) : Prop :=
 Valid t /\ Root t = first /\ Low t = lo /\ High t = hi /\
 (forall k x, In (k,x) (View t) -> x = Znth k xs 0).
Definition TreeBelow (nodes : Z) (t : Tree) : Assertion :=
 match t with
 | Empty => emp
 | Node _ _ _ _ lt rt => HeapTree nodes lt ** HeapTree nodes rt
 end.

Definition LeftRoot (t : Tree) : Z :=
 match t with Empty => -1 | Node _ _ _ _ lt _ => Root lt end.
Definition RightRoot (t : Tree) : Z :=
 match t with Empty => -1 | Node _ _ _ _ _ rt => Root rt end.
