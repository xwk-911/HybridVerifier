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

Inductive Tree : Type := Empty : Tree | Node : Z -> Z -> Z -> Tree -> Tree -> Tree.
Definition Root (tree : Tree) : Z := match tree with Empty => -1 | Node i _ _ _ _ => i end.
Definition Red (tree : Tree) : Z := match tree with Empty => 0 | Node _ _ col _ _ => col end.
Fixpoint Elements (tree : Tree) : list Z :=
 match tree with Empty => nil | Node _ key _ ltree rtree => Elements ltree ++ key :: Elements rtree end.
Definition BST (tree : Tree) : Prop := StronglySorted Z.lt (Elements tree).
Definition JoinHeight (col : Z) (lh rh : option Z) : option Z :=
 match lh,rh with
 | Some x, Some y => if Z.eqb x y then Some (x + if Z.eqb col 0 then 1 else 0) else None
 | _,_ => None
 end.
Fixpoint Height (tree : Tree) : option Z :=
 match tree with Empty => Some 1 | Node _ _ col ltree rtree => JoinHeight col (Height ltree) (Height rtree) end.
Definition BlackHeight (tree : Tree) : Z := match Height tree with Some h => h | None => -1 end.
Definition FlipResult (before after : Tree) : Prop :=
 Root after = Root before /\ Elements after = Elements before /\
 (BST after <-> BST before) /\ BlackHeight after = BlackHeight before /\
 Red after = 1-Red before.
Definition RotationResult (before after : Tree) : Prop :=
 BST after /\ Elements after = Elements before /\
 BlackHeight after = BlackHeight before /\ Red after = Red before.
Definition NodeFields (nodes node_id key col ltree rtree : Z) : Assertion :=
 &(((nodes+node_id*sizeof("RBNode"))) # "RBNode" ->ₛ "val") # Int |-> key **
 &(((nodes+node_id*sizeof("RBNode"))) # "RBNode" ->ₛ "red") # Int |-> col **
 &(((nodes+node_id*sizeof("RBNode"))) # "RBNode" ->ₛ "left") # Int |-> ltree **
 &(((nodes+node_id*sizeof("RBNode"))) # "RBNode" ->ₛ "right") # Int |-> rtree.
Fixpoint HeapTree (nodes : Z) (tree : Tree) : Assertion :=
 match tree with
 | Empty => emp
 | Node node_id key col ltree rtree =>
   “0 <= node_id /\ node_id <= 2147483647 /\ 0 <= col /\ col <= 1” &&
   (NodeFields nodes node_id key col (Root ltree) (Root rtree) ** HeapTree nodes ltree ** HeapTree nodes rtree)
 end.
