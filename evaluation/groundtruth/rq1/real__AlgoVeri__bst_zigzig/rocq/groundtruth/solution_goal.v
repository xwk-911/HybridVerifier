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
Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzig.rocq.spec_lib.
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

(*----- Function algoveri_bst_zigzig -----*)

Definition algoveri_bst_zigzig_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))))) = (Elements ((Node (retval_2) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))))) (PreH3 : (retval_2 = parent_index)) (PreH4 : ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)))))) (PreH5 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
|--
  “ (retval = grand_index) ” 
  &&  “ (BST (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) ) ” 
  &&  “ ((Elements ((Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d))))) ”
  &&  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))))) = (Elements ((Node (retval_2) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))))) (PreH3 : (retval_2 = parent_index)) (PreH4 : ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)))))) (PreH5 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
|--
  “ (BST (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) ) ”
  &&  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
).

Definition algoveri_bst_zigzig_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))))) = (Elements ((Node (retval_2) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))))) (PreH3 : (retval_2 = parent_index)) (PreH4 : ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)))))) (PreH5 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
|--
  “ (BST (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) ) ”
.

Definition algoveri_bst_zigzig_return_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = grand_index)) (PreH2 : ((Elements ((Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))))) = (Elements ((Node (retval_2) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))))) (PreH3 : (retval_2 = parent_index)) (PreH4 : ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)))))) (PreH5 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (retval_2) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
|--
  (HeapTree nodes_pre (Node (grand_index) (gv) (a) ((Node (parent_index) (pv) (b) ((Node (root_pre) (rv) (c) (d)))))) )
.

Definition algoveri_bst_zigzig_partial_solve_wit_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (PreH1 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )
|--
  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) ) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )
.

Definition algoveri_bst_zigzig_partial_solve_wit_2 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (gv: Z) (pv: Z) (rv: Z) (grand_index: Z) (parent_index: Z) (retval: Z) (PreH1 : (retval = parent_index)) (PreH2 : ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)))))) (PreH3 : (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) )) ,
  (HeapTree nodes_pre (Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) )
|--
  “ (retval = parent_index) ” 
  &&  “ ((Elements ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))))) = (Elements ((Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d))))) ” 
  &&  “ (BST (Node (root_pre) (rv) ((Node (parent_index) (pv) ((Node (grand_index) (gv) (a) (b))) (c))) (d)) ) ”
  &&  (HeapTree nodes_pre (Node (retval) (pv) ((Node (grand_index) (gv) (a) (b))) ((Node (root_pre) (rv) (c) (d)))) )
.

Module Type VC_Correct.


Axiom proof_of_rotate_right_entail_wit_1 : rotate_right_entail_wit_1.
Axiom proof_of_rotate_right_return_wit_1 : rotate_right_return_wit_1.
Axiom proof_of_algoveri_bst_zigzig_return_wit_1 : algoveri_bst_zigzig_return_wit_1.
Axiom proof_of_algoveri_bst_zigzig_partial_solve_wit_1 : algoveri_bst_zigzig_partial_solve_wit_1.
Axiom proof_of_algoveri_bst_zigzig_partial_solve_wit_2 : algoveri_bst_zigzig_partial_solve_wit_2.

End VC_Correct.
