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
Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_rotateright.rocq.spec_lib.
Local Open Scope sac.

(*----- Function algoveri_llrbt_rotateright -----*)

Definition algoveri_llrbt_rotateright_safety_wit_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= child_index)) (PreH4 : (child_index <= INT_MAX)) (PreH5 : (0 <= col)) (PreH6 : (col <= 1)) (PreH7 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  ((( &( "child" ) )) # Int  |-> child_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_llrbt_rotateright_entail_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (child_index <= INT_MAX) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col <= 1) ” 
  &&  “ (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) ) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (child_index <= INT_MAX) ” 
  &&  “ (0 <= child_index) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
).

Definition algoveri_llrbt_rotateright_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (child_index <= INT_MAX) ”
.

Definition algoveri_llrbt_rotateright_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (0 <= child_index) ”
.

Definition algoveri_llrbt_rotateright_entail_wit_1_split_goal_3 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition algoveri_llrbt_rotateright_entail_wit_1_split_goal_4 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  “ (0 <= root_pre) ”
.

Definition algoveri_llrbt_rotateright_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) (PreH3 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> child_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
.

Definition algoveri_llrbt_rotateright_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= child_index)) (PreH4 : (child_index <= INT_MAX)) (PreH5 : (0 <= col)) (PreH6 : (col <= 1)) (PreH7 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (child_index = child_index) ” 
  &&  “ (RotationResult (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) ) ”
  &&  (HeapTree nodes_pre (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (col <= INT_MAX)) (PreH4 : (cv <= INT_MAX)) (PreH5 : ((Root (c)) <= INT_MAX)) (PreH6 : ((Root (b)) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : (rv <= INT_MAX)) (PreH9 : (root_pre >= INT_MIN)) (PreH10 : ((Root (a)) >= INT_MIN)) (PreH11 : (col >= INT_MIN)) (PreH12 : (cv >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : ((Root (b)) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : (rv >= INT_MIN)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (0 <= child_index)) (PreH20 : (child_index <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= 1)) (PreH23 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (RotationResult (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) ) ”
  &&  (HeapTree nodes_pre (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) )
).

Definition algoveri_llrbt_rotateright_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (col <= INT_MAX)) (PreH4 : (cv <= INT_MAX)) (PreH5 : ((Root (c)) <= INT_MAX)) (PreH6 : ((Root (b)) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : (rv <= INT_MAX)) (PreH9 : (root_pre >= INT_MIN)) (PreH10 : ((Root (a)) >= INT_MIN)) (PreH11 : (col >= INT_MIN)) (PreH12 : (cv >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : ((Root (b)) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : (rv >= INT_MIN)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (0 <= child_index)) (PreH20 : (child_index <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= 1)) (PreH23 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  “ (RotationResult (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) ) ”
.

Definition algoveri_llrbt_rotateright_return_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (c: Tree) (b: Tree) (a: Tree) (col: Z) (cv: Z) (rv: Z) (child_index: Z) (PreH1 : (root_pre <= INT_MAX)) (PreH2 : ((Root (a)) <= INT_MAX)) (PreH3 : (col <= INT_MAX)) (PreH4 : (cv <= INT_MAX)) (PreH5 : ((Root (c)) <= INT_MAX)) (PreH6 : ((Root (b)) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : (rv <= INT_MAX)) (PreH9 : (root_pre >= INT_MIN)) (PreH10 : ((Root (a)) >= INT_MIN)) (PreH11 : (col >= INT_MIN)) (PreH12 : (cv >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : ((Root (b)) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : (rv >= INT_MIN)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (0 <= child_index)) (PreH20 : (child_index <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= 1)) (PreH23 : (BST (Node (root_pre) (rv) (col) ((Node (child_index) (cv) (1) (a) (b))) (c)) )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> cv)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (child_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> root_pre)
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
|--
  (HeapTree nodes_pre (Node (child_index) (cv) (col) (a) ((Node (root_pre) (rv) (1) (b) (c)))) )
.

Module Type VC_Correct.


Axiom proof_of_algoveri_llrbt_rotateright_safety_wit_1 : algoveri_llrbt_rotateright_safety_wit_1.
Axiom proof_of_algoveri_llrbt_rotateright_entail_wit_1 : algoveri_llrbt_rotateright_entail_wit_1.
Axiom proof_of_algoveri_llrbt_rotateright_return_wit_1 : algoveri_llrbt_rotateright_return_wit_1.

End VC_Correct.
