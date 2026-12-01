Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.spec_lib.
Local Open Scope sac.

(*----- Function rotate_right -----*)

Definition rotate_right_entail_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (child_index <= INT_MAX) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (child_index <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
).

Definition rotate_right_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (child_index <= INT_MAX) ”
.

Definition rotate_right_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (0 <= child_index) ”
.

Definition rotate_right_entail_wit_1_split_goal_3 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition rotate_right_entail_wit_1_split_goal_4 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  “ (0 <= root_pre) ”
.

Definition rotate_right_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c)) )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
.

Definition rotate_right_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= child_index)) (PreH4 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (child_index = child_index) ” 
  &&  “ ((Elements ((Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))))) = (Elements ((Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c))))) ”
  &&  (HeapTree nodes_pre (Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (c)) <= INT_MAX)) (PreH5 : ((Root (b)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : (root_pre >= INT_MIN)) (PreH8 : ((Root (a)) >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (c)) >= INT_MIN)) (PreH11 : ((Root (b)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ ((Elements ((Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))))) = (Elements ((Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c))))) ”
  &&  (HeapTree nodes_pre (Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))) )
).

Definition rotate_right_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (c)) <= INT_MAX)) (PreH5 : ((Root (b)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : (root_pre >= INT_MIN)) (PreH8 : ((Root (a)) >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (c)) >= INT_MIN)) (PreH11 : ((Root (b)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ ((Elements ((Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))))) = (Elements ((Node (root_pre) (root_value) ((Node (child_index) (child_value) (a) (b))) (c))))) ”
.

Definition rotate_right_return_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (c)) <= INT_MAX)) (PreH5 : ((Root (b)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : (root_pre >= INT_MIN)) (PreH8 : ((Root (a)) >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (c)) >= INT_MIN)) (PreH11 : ((Root (b)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  (HeapTree nodes_pre (Node (child_index) (child_value) (a) ((Node (root_pre) (root_value) (b) (c)))) )
.

(*----- Function rotate_left -----*)

Definition rotate_left_entail_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (child_index <= INT_MAX) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (child_index <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
).

Definition rotate_left_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (child_index <= INT_MAX) ”
.

Definition rotate_left_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (0 <= child_index) ”
.

Definition rotate_left_entail_wit_1_split_goal_3 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition rotate_left_entail_wit_1_split_goal_4 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  “ (0 <= root_pre) ”
.

Definition rotate_left_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) ,
  (HeapTree nodes_pre (Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c)))) )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
.

Definition rotate_left_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= child_index)) (PreH4 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (child_index = child_index) ” 
  &&  “ ((Elements ((Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)))) = (Elements ((Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c))))))) ”
  &&  (HeapTree nodes_pre (Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : ((Root (c)) <= INT_MAX)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : ((Root (c)) >= INT_MIN)) (PreH8 : (root_pre >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (b)) >= INT_MIN)) (PreH11 : ((Root (a)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ ((Elements ((Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)))) = (Elements ((Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c))))))) ”
  &&  (HeapTree nodes_pre (Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)) )
).

Definition rotate_left_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : ((Root (c)) <= INT_MAX)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : ((Root (c)) >= INT_MIN)) (PreH8 : (root_pre >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (b)) >= INT_MIN)) (PreH11 : ((Root (a)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ ((Elements ((Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)))) = (Elements ((Node (root_pre) (root_value) (a) ((Node (child_index) (child_value) (b) (c))))))) ”
.

Definition rotate_left_return_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (child_value: Z) (root_value: Z) (child_index: Z) (PreH1 : ((Root (c)) <= INT_MAX)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (child_value <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : (root_value <= INT_MAX)) (PreH7 : ((Root (c)) >= INT_MIN)) (PreH8 : (root_pre >= INT_MIN)) (PreH9 : (child_value >= INT_MIN)) (PreH10 : ((Root (b)) >= INT_MIN)) (PreH11 : ((Root (a)) >= INT_MIN)) (PreH12 : (root_value >= INT_MIN)) (PreH13 : (0 <= root_pre)) (PreH14 : (root_pre <= INT_MAX)) (PreH15 : (0 <= child_index)) (PreH16 : (child_index <= INT_MAX)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> root_value)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> child_value)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (child_index * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  (HeapTree nodes_pre (Node (child_index) (child_value) ((Node (root_pre) (root_value) (a) (b))) (c)) )
.

(*----- Function algoveri_bst_zigzag -----*)

Definition algoveri_bst_zigzag_entail_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) ) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> parent_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre (Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))) )
  **  (HeapTree nodes_pre d )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )
|--
  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> parent_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre (Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))) )
  **  (HeapTree nodes_pre d )
).

Definition algoveri_bst_zigzag_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition algoveri_bst_zigzag_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )
|--
  “ (0 <= root_pre) ”
.

Definition algoveri_bst_zigzag_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> parent_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre (Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))) )
  **  (HeapTree nodes_pre d )
.

Definition algoveri_bst_zigzag_entail_wit_2 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)))) = (Elements ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))))))) (PreH3 : (0 <= root_pre)) (PreH4 : (root_pre <= INT_MAX)) (PreH5 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre d )
|--
  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) ) ” 
  &&  “ ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d))))) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (rv <= INT_MAX)) (PreH4 : ((Root (d)) >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (rv >= INT_MIN)) (PreH7 : (retval = grand_index)) (PreH8 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)))) = (Elements ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))))))) (PreH9 : (0 <= root_pre)) (PreH10 : (root_pre <= INT_MAX)) (PreH11 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre d )
|--
  “ ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d))))) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)) )
).

Definition algoveri_bst_zigzag_entail_wit_2_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (rv <= INT_MAX)) (PreH4 : ((Root (d)) >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (rv >= INT_MIN)) (PreH7 : (retval = grand_index)) (PreH8 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)))) = (Elements ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))))))) (PreH9 : (0 <= root_pre)) (PreH10 : (root_pre <= INT_MAX)) (PreH11 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre d )
|--
  “ ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d))))) ”
.

Definition algoveri_bst_zigzag_entail_wit_2_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (rv <= INT_MAX)) (PreH4 : ((Root (d)) >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (rv >= INT_MIN)) (PreH7 : (retval = grand_index)) (PreH8 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)))) = (Elements ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))))))) (PreH9 : (0 <= root_pre)) (PreH10 : (root_pre <= INT_MAX)) (PreH11 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre d )
|--
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)) )
.

Definition algoveri_bst_zigzag_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))))) (PreH3 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) (PreH4 : ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)))))) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) )
|--
  “ (retval = grand_index) ” 
  &&  “ (BST (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) ) ” 
  &&  “ ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d))))) ”
  &&  (HeapTree nodes_pre (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) )
) \/
(
forall (root_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))))) (PreH3 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) (PreH4 : ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)))))) ,
  TT && emp 
|--
  “ (BST (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) ) ”
  &&  emp
).

Definition algoveri_bst_zigzag_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))))) (PreH3 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) (PreH4 : ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)))))) ,
  (BST (Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) )
.

Definition algoveri_bst_zigzag_partial_solve_wit_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> parent_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre (Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))) )
  **  (HeapTree nodes_pre d )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) ) ”
  &&  (HeapTree nodes_pre (Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c)))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "left")) # Int  |-> parent_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "TreeNode" ))))  # "TreeNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre d )
.

Definition algoveri_bst_zigzag_partial_solve_wit_2 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) )) (PreH2 : ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)))))) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)) )
|--
  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d)) ) ” 
  &&  “ ((Elements ((Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) (a) ((Node (grand_index) (gv) (b) (c))))) (d))))) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (grand_index) (gv) ((Node (parent_index) (pv) (a) (b))) (c))) (d)) )
.

Module Type VC_Correct.


Axiom proof_of_rotate_right_entail_wit_1 : rotate_right_entail_wit_1.
Axiom proof_of_rotate_right_return_wit_1 : rotate_right_return_wit_1.
Axiom proof_of_rotate_left_entail_wit_1 : rotate_left_entail_wit_1.
Axiom proof_of_rotate_left_return_wit_1 : rotate_left_return_wit_1.
Axiom proof_of_algoveri_bst_zigzag_entail_wit_1 : algoveri_bst_zigzag_entail_wit_1.
Axiom proof_of_algoveri_bst_zigzag_entail_wit_2 : algoveri_bst_zigzag_entail_wit_2.
Axiom proof_of_algoveri_bst_zigzag_return_wit_1 : algoveri_bst_zigzag_return_wit_1.
Axiom proof_of_algoveri_bst_zigzag_partial_solve_wit_1 : algoveri_bst_zigzag_partial_solve_wit_1.
Axiom proof_of_algoveri_bst_zigzag_partial_solve_wit_2 : algoveri_bst_zigzag_partial_solve_wit_2.

End VC_Correct.
