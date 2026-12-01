Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Sorted.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Inductive Tree : Type :=
| Empty : Tree
| Node : Z -> Z -> Tree -> Tree -> Tree.
Definition Root (tree : Tree) : Z := match tree with Empty => -1 | Node i _ _ _ => i end.
Fixpoint Elements (tree : Tree) : list Z :=
  match tree with Empty => nil | Node _ key ltree rtree => Elements ltree ++ key :: Elements rtree end.
Definition BST (tree : Tree) : Prop := StronglySorted Z.lt (Elements tree).
Definition NodeFields (nodes node_id key ltree rtree : Z) : Assertion :=
  &(((nodes+node_id*sizeof("TreeNode"))) # "TreeNode" ->ₛ "val") # Int |-> key **
  &(((nodes+node_id*sizeof("TreeNode"))) # "TreeNode" ->ₛ "left") # Int |-> ltree **
  &(((nodes+node_id*sizeof("TreeNode"))) # "TreeNode" ->ₛ "right") # Int |-> rtree.
Fixpoint HeapTree (nodes : Z) (tree : Tree) : Assertion :=
  match tree with
  | Empty => emp
  | Node node_id key ltree rtree =>
      “0 <= node_id /\ node_id <= 2147483647” &&
      (NodeFields nodes node_id key (Root ltree) (Root rtree) ** HeapTree nodes ltree ** HeapTree nodes rtree)
  end.
