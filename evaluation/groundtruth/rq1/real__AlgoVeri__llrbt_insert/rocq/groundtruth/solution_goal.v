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
Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq.helper_lib.
Local Open Scope sac.

(*----- Function new_rb_node -----*)

Definition new_rb_node_safety_wit_1 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |->_)
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition new_rb_node_safety_wit_2 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |->_)
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_rb_node_safety_wit_3 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |->_)
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition new_rb_node_safety_wit_4 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |->_)
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_rb_node_safety_wit_5 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (-1))
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ ((fresh + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (fresh + 1 )) ”
.

Definition new_rb_node_safety_wit_6 := 
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "red" ) )) # Int  |-> red_pre)
  **  ((( &( "idx" ) )) # Int  |-> fresh)
  **  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (-1))
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_rb_node_entail_wit_1 := 
(
forall (red_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (0 <= red_pre) ” 
  &&  “ (red_pre <= 1) ”
  &&  ((used_pre) # Int  |-> fresh)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |->_)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |->_)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |->_)
  **  (Pool nodes_pre (fresh + 1 ) limit )
) \/
(
forall (red_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  (Pool nodes_pre fresh limit )
|--
  EX (x_4: Z)  (x_3: Z)  (x_2: Z)  (x: Z) ,
  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (0 <= red_pre) ” 
  &&  “ (red_pre <= 1) ”
  &&  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> x_4)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> x_3)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> x_2)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> x)
  **  (Pool nodes_pre (fresh + 1 ) limit )
).

Definition new_rb_node_return_wit_1 := 
(
forall (red_pre: Z) (val_pre: Z) (used_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : (0 <= fresh)) (PreH2 : (fresh < limit)) (PreH3 : (limit <= INT_MAX)) (PreH4 : (0 <= red_pre)) (PreH5 : (red_pre <= 1)) ,
  ((used_pre) # Int  |-> (fresh + 1 ))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (-1))
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  “ (fresh = fresh) ”
  &&  ((used_pre) # Int  |-> (fresh + 1 ))
  **  (HeapTree nodes_pre (Node (fresh) (val_pre) (red_pre) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
) \/
(
forall (red_pre: Z) (val_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (red_pre <= INT_MAX)) (PreH3 : (val_pre <= INT_MAX)) (PreH4 : ((-1) >= INT_MIN)) (PreH5 : (red_pre >= INT_MIN)) (PreH6 : (val_pre >= INT_MIN)) (PreH7 : (0 <= fresh)) (PreH8 : (fresh < limit)) (PreH9 : (limit <= INT_MAX)) (PreH10 : (0 <= red_pre)) (PreH11 : (red_pre <= 1)) ,
  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (-1))
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  (HeapTree nodes_pre (Node (fresh) (val_pre) (red_pre) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
).

Definition new_rb_node_return_wit_1_split_goal_spatial := 
forall (red_pre: Z) (val_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (red_pre <= INT_MAX)) (PreH3 : (val_pre <= INT_MAX)) (PreH4 : ((-1) >= INT_MIN)) (PreH5 : (red_pre >= INT_MIN)) (PreH6 : (val_pre >= INT_MIN)) (PreH7 : (0 <= fresh)) (PreH8 : (fresh < limit)) (PreH9 : (limit <= INT_MAX)) (PreH10 : (0 <= red_pre)) (PreH11 : (red_pre <= 1)) ,
  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> red_pre)
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (fresh * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (-1))
  **  (Pool nodes_pre (fresh + 1 ) limit )
|--
  (HeapTree nodes_pre (Node (fresh) (val_pre) (red_pre) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
.

(*----- Function is_red -----*)

Definition is_red_safety_wit_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "idx" ) )) # Int  |-> idx_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_red_safety_wit_2 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre < 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "idx" ) )) # Int  |-> idx_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_red_safety_wit_3 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "idx" ) )) # Int  |-> idx_pre)
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_red_entail_wit_1 := 
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (idx_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (idx_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition is_red_entail_wit_1_split_goal_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition is_red_entail_wit_1_split_goal_2 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition is_red_entail_wit_1_split_goal_3 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (idx_pre <= INT_MAX) ”
.

Definition is_red_entail_wit_1_split_goal_4 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition is_red_entail_wit_1_split_goal_spatial := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition is_red_return_wit_1 := 
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Color (tree)) = 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= idx_pre)) (PreH5 : (idx_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 0 ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) = 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 0 ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition is_red_return_wit_1_split_goal_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) = 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 0 ) ”
.

Definition is_red_return_wit_1_split_goal_spatial := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) = 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition is_red_return_wit_2 := 
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Color (tree)) <> 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= idx_pre)) (PreH5 : (idx_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 1 ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) <> 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 1 ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition is_red_return_wit_2_split_goal_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) <> 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (RedFlag tree 1 ) ”
.

Definition is_red_return_wit_2_split_goal_spatial := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Color (tree)) <> 0)) (PreH10 : (idx_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= idx_pre)) (PreH13 : (idx_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition is_red_return_wit_3 := 
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre < 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (RedFlag tree 0 ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (idx_pre: Z) (tree: Tree) (PreH1 : (idx_pre < 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  TT && emp 
|--
  “ (RedFlag tree 0 ) ”
  &&  emp
).

Definition is_red_return_wit_3_split_goal_1 := 
forall (idx_pre: Z) (tree: Tree) (PreH1 : (idx_pre < 0)) (PreH2 : (idx_pre = (Root (tree)))) ,
  (RedFlag tree 0 )
.

(*----- Function left_of -----*)

Definition left_of_safety_wit_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre = (Root (tree)))) (PreH2 : (0 <= idx_pre)) (PreH3 : (idx_pre <= INT_MAX)) (PreH4 : (Present tree )) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "idx" ) )) # Int  |-> idx_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition left_of_safety_wit_2 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre < 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "idx" ) )) # Int  |-> idx_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ False ”
.

Definition left_of_entail_wit_1 := 
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  (HeapTree nodes_pre tree )
|--
  “ (idx_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ”
  &&  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition left_of_entail_wit_1_split_goal_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition left_of_entail_wit_1_split_goal_2 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition left_of_entail_wit_1_split_goal_spatial := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre >= 0)) (PreH2 : (idx_pre = (Root (tree)))) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (Present tree )) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition left_of_return_wit_1 := 
forall (idx_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (idx_pre = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= idx_pre)) (PreH4 : (idx_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (idx_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

(*----- Function rotate_left_rb -----*)

Definition rotate_left_rb_safety_wit_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotate_left_rb_safety_wit_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((( &( "x" ) )) # Int  |-> (Root ((Right (tree)))))
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotate_left_rb_safety_wit_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (x = (Root ((Right (tree)))))) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) (PreH7 : (0 <= x)) (PreH8 : (x <= INT_MAX)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotate_left_rb_entail_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition rotate_left_rb_entail_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition rotate_left_rb_entail_wit_1_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition rotate_left_rb_entail_wit_1_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre <= INT_MAX) ”
.

Definition rotate_left_rb_entail_wit_1_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition rotate_left_rb_entail_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition rotate_left_rb_entail_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Root ((Right (tree))))) ” 
  &&  “ ((Root ((Right (tree)))) <= INT_MAX) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) <= INT_MAX) ”
  &&  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
).

Definition rotate_left_rb_entail_wit_2_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) <= INT_MAX) ”
.

Definition rotate_left_rb_entail_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
.

Definition rotate_left_rb_return_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (x = (Root ((Right (tree)))))) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) (PreH7 : (0 <= x)) (PreH8 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (x = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : ((Root ((Right ((Right (tree)))))) <= INT_MAX)) (PreH2 : (h_pre <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Right (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Left ((Right (tree)))))) <= INT_MAX)) (PreH6 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : ((Root ((Right ((Right (tree)))))) >= INT_MIN)) (PreH10 : (h_pre >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Right (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Left ((Right (tree)))))) >= INT_MIN)) (PreH14 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Right (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (x = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
).

Definition rotate_left_rb_return_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : ((Root ((Right ((Right (tree)))))) <= INT_MAX)) (PreH2 : (h_pre <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Right (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Left ((Right (tree)))))) <= INT_MAX)) (PreH6 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : ((Root ((Right ((Right (tree)))))) >= INT_MIN)) (PreH10 : (h_pre >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Right (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Left ((Right (tree)))))) >= INT_MIN)) (PreH14 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Right (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (x = (Root ((RotateLeft (tree))))) ”
.

Definition rotate_left_rb_return_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : ((Root ((Right ((Right (tree)))))) <= INT_MAX)) (PreH2 : (h_pre <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Right (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Left ((Right (tree)))))) <= INT_MAX)) (PreH6 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : ((Root ((Right ((Right (tree)))))) >= INT_MIN)) (PreH10 : (h_pre >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Right (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Left ((Right (tree)))))) >= INT_MIN)) (PreH14 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Right (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  (HeapTree nodes_pre (RotateLeft (tree)) )
.

Definition rotate_left_rb_return_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Right (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
).

Definition rotate_left_rb_return_wit_2_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Right (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
.

Definition rotate_left_rb_return_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Right (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (RotateLeft (tree)) )
.

Definition rotate_left_rb_return_wit_3 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
  &&  (HeapTree nodes_pre (RotateLeft (tree)) )
).

Definition rotate_left_rb_return_wit_3_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateLeft (tree))))) ”
.

Definition rotate_left_rb_return_wit_3_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (RotateLeft (tree)) )
.

(*----- Function rotate_right_rb -----*)

Definition rotate_right_rb_safety_wit_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotate_right_rb_safety_wit_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((( &( "x" ) )) # Int  |-> (Root ((Left (tree)))))
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotate_right_rb_safety_wit_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (x = (Root ((Left (tree)))))) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) (PreH7 : (0 <= x)) (PreH8 : (x <= INT_MAX)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> h_pre)
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotate_right_rb_entail_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition rotate_right_rb_entail_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition rotate_right_rb_entail_wit_1_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition rotate_right_rb_entail_wit_1_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre <= INT_MAX) ”
.

Definition rotate_right_rb_entail_wit_1_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition rotate_right_rb_entail_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition rotate_right_rb_entail_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Root ((Left (tree))))) ” 
  &&  “ ((Root ((Left (tree)))) <= INT_MAX) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) <= INT_MAX) ”
  &&  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
).

Definition rotate_right_rb_entail_wit_2_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) <= INT_MAX) ”
.

Definition rotate_right_rb_entail_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
.

Definition rotate_right_rb_return_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (x = (Root ((Left (tree)))))) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) (PreH7 : (0 <= x)) (PreH8 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> h_pre)
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
|--
  “ (x = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre <= INT_MAX)) (PreH2 : ((Root ((Left ((Left (tree)))))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Left (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right ((Left (tree)))))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : (h_pre >= INT_MIN)) (PreH10 : ((Root ((Left ((Left (tree)))))) >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Left (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH14 : ((Root ((Right ((Left (tree)))))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Left (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> h_pre)
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
|--
  “ (x = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
).

Definition rotate_right_rb_return_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre <= INT_MAX)) (PreH2 : ((Root ((Left ((Left (tree)))))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Left (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right ((Left (tree)))))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : (h_pre >= INT_MIN)) (PreH10 : ((Root ((Left ((Left (tree)))))) >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Left (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH14 : ((Root ((Right ((Left (tree)))))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Left (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> h_pre)
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
|--
  “ (x = (Root ((RotateRight (tree))))) ”
.

Definition rotate_right_rb_return_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (x: Z) (PreH1 : (h_pre <= INT_MAX)) (PreH2 : ((Root ((Left ((Left (tree)))))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key ((Left (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right ((Left (tree)))))) <= INT_MAX)) (PreH7 : (1 <= INT_MAX)) (PreH8 : ((Key (tree)) <= INT_MAX)) (PreH9 : (h_pre >= INT_MIN)) (PreH10 : ((Root ((Left ((Left (tree)))))) >= INT_MIN)) (PreH11 : ((Color (tree)) >= INT_MIN)) (PreH12 : ((Key ((Left (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH14 : ((Root ((Right ((Left (tree)))))) >= INT_MIN)) (PreH15 : (1 >= INT_MIN)) (PreH16 : ((Key (tree)) >= INT_MIN)) (PreH17 : (h_pre = (Root (tree)))) (PreH18 : (x = (Root ((Left (tree)))))) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) (PreH23 : (0 <= x)) (PreH24 : (x <= INT_MAX)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 1)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + (x * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> h_pre)
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
|--
  (HeapTree nodes_pre (RotateRight (tree)) )
.

Definition rotate_right_rb_return_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
).

Definition rotate_right_rb_return_wit_2_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
.

Definition rotate_right_rb_return_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (RotateRight (tree)) )
.

Definition rotate_right_rb_return_wit_3 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
  &&  (HeapTree nodes_pre (RotateRight (tree)) )
).

Definition rotate_right_rb_return_wit_3_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((RotateRight (tree))))) ”
.

Definition rotate_right_rb_return_wit_3_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (RotateRight (tree)) )
.

(*----- Function flip_colors_rb -----*)

Definition flip_colors_rb_safety_wit_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flip_colors_rb_safety_wit_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h_pre)) (PreH4 : (h_pre <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flip_colors_rb_safety_wit_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition flip_colors_rb_safety_wit_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ ((1 - (Color (tree)) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (Color (tree)) )) ”
.

Definition flip_colors_rb_safety_wit_5 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flip_colors_rb_safety_wit_6 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ ((1 - (Color ((Left (tree)))) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (Color ((Left (tree)))) )) ”
.

Definition flip_colors_rb_safety_wit_7 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flip_colors_rb_safety_wit_8 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Left (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ ((1 - (Color ((Right (tree)))) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (Color ((Right (tree)))) )) ”
.

Definition flip_colors_rb_safety_wit_9 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Left (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition flip_colors_rb_entail_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition flip_colors_rb_entail_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition flip_colors_rb_entail_wit_1_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition flip_colors_rb_entail_wit_1_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre <= INT_MAX) ”
.

Definition flip_colors_rb_entail_wit_1_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition flip_colors_rb_entail_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition flip_colors_rb_entail_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Root ((Left (tree))))) ” 
  &&  “ ((Root ((Left (tree)))) <= INT_MAX) ” 
  &&  “ ((Root ((Right (tree)))) <= INT_MAX) ” 
  &&  “ (0 <= (Root ((Right (tree))))) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color ((Left (tree))))) ” 
  &&  “ ((Color ((Left (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Right (tree))))) ” 
  &&  “ ((Color ((Right (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color ((Right (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Right (tree))))) ” 
  &&  “ ((Color ((Left (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Left (tree))))) ” 
  &&  “ ((Root ((Right (tree)))) <= INT_MAX) ” 
  &&  “ ((Root ((Left (tree)))) <= INT_MAX) ”
  &&  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
).

Definition flip_colors_rb_entail_wit_2_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color ((Right (tree)))) <= 1) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= (Color ((Right (tree))))) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color ((Left (tree)))) <= 1) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= (Color ((Left (tree))))) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_5 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) <= INT_MAX) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_6 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) <= INT_MAX) ”
.

Definition flip_colors_rb_entail_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) >= 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
.

Definition flip_colors_rb_return_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) < 0)) (PreH2 : ((Root ((Left (tree)))) >= 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h_pre)) (PreH6 : (h_pre <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Right (tree)))) < 0)) (PreH10 : ((Root ((Left (tree)))) >= 0)) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (Present tree )) (PreH13 : (0 <= h_pre)) (PreH14 : (h_pre <= INT_MAX)) (PreH15 : (0 <= (Color (tree)))) (PreH16 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
).

Definition flip_colors_rb_return_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Right (tree)))) < 0)) (PreH10 : ((Root ((Left (tree)))) >= 0)) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (Present tree )) (PreH13 : (0 <= h_pre)) (PreH14 : (h_pre <= INT_MAX)) (PreH15 : (0 <= (Color (tree)))) (PreH16 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
.

Definition flip_colors_rb_return_wit_2 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Left (tree)))) < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h_pre)) (PreH5 : (h_pre <= INT_MAX)) (PreH6 : (0 <= (Color (tree)))) (PreH7 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
).

Definition flip_colors_rb_return_wit_2_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) < 0)) (PreH10 : (h_pre = (Root (tree)))) (PreH11 : (Present tree )) (PreH12 : (0 <= h_pre)) (PreH13 : (h_pre <= INT_MAX)) (PreH14 : (0 <= (Color (tree)))) (PreH15 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
.

Definition flip_colors_rb_return_wit_3 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
).

Definition flip_colors_rb_return_wit_3_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
.

Definition flip_colors_rb_return_wit_4 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= h_pre)) (PreH3 : (h_pre <= INT_MAX)) (PreH4 : (0 <= (Root ((Left (tree)))))) (PreH5 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH7 : (0 <= (Root ((Right (tree)))))) (PreH8 : (0 <= (Color (tree)))) (PreH9 : ((Color (tree)) <= 1)) (PreH10 : (0 <= (Color ((Left (tree)))))) (PreH11 : ((Color ((Left (tree)))) <= 1)) (PreH12 : (0 <= (Color ((Right (tree)))))) (PreH13 : ((Color ((Right (tree)))) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Left (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Right (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right ((Right (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Right (tree)))))) <= INT_MAX)) (PreH3 : ((1 - (Color ((Right (tree)))) ) <= INT_MAX)) (PreH4 : ((Key ((Right (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left (tree)))))) <= INT_MAX)) (PreH6 : ((Root ((Left ((Left (tree)))))) <= INT_MAX)) (PreH7 : ((1 - (Color ((Left (tree)))) ) <= INT_MAX)) (PreH8 : ((Key ((Left (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH10 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH11 : ((1 - (Color (tree)) ) <= INT_MAX)) (PreH12 : ((Key (tree)) <= INT_MAX)) (PreH13 : ((Root ((Right ((Right (tree)))))) >= INT_MIN)) (PreH14 : ((Root ((Left ((Right (tree)))))) >= INT_MIN)) (PreH15 : ((1 - (Color ((Right (tree)))) ) >= INT_MIN)) (PreH16 : ((Key ((Right (tree)))) >= INT_MIN)) (PreH17 : ((Root ((Right ((Left (tree)))))) >= INT_MIN)) (PreH18 : ((Root ((Left ((Left (tree)))))) >= INT_MIN)) (PreH19 : ((1 - (Color ((Left (tree)))) ) >= INT_MIN)) (PreH20 : ((Key ((Left (tree)))) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((1 - (Color (tree)) ) >= INT_MIN)) (PreH24 : ((Key (tree)) >= INT_MIN)) (PreH25 : (h_pre = (Root (tree)))) (PreH26 : (0 <= h_pre)) (PreH27 : (h_pre <= INT_MAX)) (PreH28 : (0 <= (Root ((Left (tree)))))) (PreH29 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH30 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH31 : (0 <= (Root ((Right (tree)))))) (PreH32 : (0 <= (Color (tree)))) (PreH33 : ((Color (tree)) <= 1)) (PreH34 : (0 <= (Color ((Left (tree)))))) (PreH35 : ((Color ((Left (tree)))) <= 1)) (PreH36 : (0 <= (Color ((Right (tree)))))) (PreH37 : ((Color ((Right (tree)))) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Left (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Right (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
).

Definition flip_colors_rb_return_wit_4_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right ((Right (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Right (tree)))))) <= INT_MAX)) (PreH3 : ((1 - (Color ((Right (tree)))) ) <= INT_MAX)) (PreH4 : ((Key ((Right (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left (tree)))))) <= INT_MAX)) (PreH6 : ((Root ((Left ((Left (tree)))))) <= INT_MAX)) (PreH7 : ((1 - (Color ((Left (tree)))) ) <= INT_MAX)) (PreH8 : ((Key ((Left (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH10 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH11 : ((1 - (Color (tree)) ) <= INT_MAX)) (PreH12 : ((Key (tree)) <= INT_MAX)) (PreH13 : ((Root ((Right ((Right (tree)))))) >= INT_MIN)) (PreH14 : ((Root ((Left ((Right (tree)))))) >= INT_MIN)) (PreH15 : ((1 - (Color ((Right (tree)))) ) >= INT_MIN)) (PreH16 : ((Key ((Right (tree)))) >= INT_MIN)) (PreH17 : ((Root ((Right ((Left (tree)))))) >= INT_MIN)) (PreH18 : ((Root ((Left ((Left (tree)))))) >= INT_MIN)) (PreH19 : ((1 - (Color ((Left (tree)))) ) >= INT_MIN)) (PreH20 : ((Key ((Left (tree)))) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((1 - (Color (tree)) ) >= INT_MIN)) (PreH24 : ((Key (tree)) >= INT_MIN)) (PreH25 : (h_pre = (Root (tree)))) (PreH26 : (0 <= h_pre)) (PreH27 : (h_pre <= INT_MAX)) (PreH28 : (0 <= (Root ((Left (tree)))))) (PreH29 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH30 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH31 : (0 <= (Root ((Right (tree)))))) (PreH32 : (0 <= (Color (tree)))) (PreH33 : ((Color (tree)) <= 1)) (PreH34 : (0 <= (Color ((Left (tree)))))) (PreH35 : ((Color ((Left (tree)))) <= 1)) (PreH36 : (0 <= (Color ((Right (tree)))))) (PreH37 : ((Color ((Right (tree)))) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color (tree)) ))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Left (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Right (tree)))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (Color ((Right (tree)))) ))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Right (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Right (tree)))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Right (tree)))))))
  **  (HeapTree nodes_pre (Left ((Left (tree)))) )
  **  (HeapTree nodes_pre (Right ((Left (tree)))) )
  **  (HeapTree nodes_pre (Left ((Right (tree)))) )
  **  (HeapTree nodes_pre (Right ((Right (tree)))) )
|--
  (HeapTree nodes_pre (FlipColors (tree)) )
.

(*----- Function fixup_rb -----*)

Definition fixup_rb_safety_wit_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  (HeapTree nodes_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fixup_rb_entail_wit_1 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition fixup_rb_entail_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition fixup_rb_entail_wit_1_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition fixup_rb_entail_wit_1_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre <= INT_MAX) ”
.

Definition fixup_rb_entail_wit_1_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition fixup_rb_entail_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition fixup_rb_entail_wit_2 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (h = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((First (tree)) = (RotateLeft (tree))) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Left (tree)) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Right (tree)) retval )) (PreH13 : (h = (Root (tree)))) (PreH14 : (Present tree )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color (tree)))) (PreH18 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ ((First (tree)) = (RotateLeft (tree))) ”
  &&  (HeapTree nodes_pre tree )
).

Definition fixup_rb_entail_wit_2_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Left (tree)) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Right (tree)) retval )) (PreH13 : (h = (Root (tree)))) (PreH14 : (Present tree )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color (tree)))) (PreH18 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ ((First (tree)) = (RotateLeft (tree))) ”
.

Definition fixup_rb_entail_wit_2_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Left (tree)) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Right (tree)) retval )) (PreH13 : (h = (Root (tree)))) (PreH14 : (Present tree )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color (tree)))) (PreH18 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  (HeapTree nodes_pre tree )
.

Definition fixup_rb_entail_wit_3_1 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (retval = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (retval = (Root ((First (tree))))) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
).

Definition fixup_rb_entail_wit_3_1_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (0 <= (Color ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (retval <= INT_MAX) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (0 <= retval) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (Present (First (tree)) ) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  “ (retval = (Root ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_1_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateLeft (tree)))))) (PreH2 : (h = (Root (tree)))) (PreH3 : (Present tree )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre (RotateLeft (tree)) )
|--
  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_entail_wit_3_2 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ ((Key (tree)) = (Key ((First (tree))))) ” 
  &&  “ ((Color (tree)) = (Color ((First (tree))))) ” 
  &&  “ ((Root ((Left (tree)))) = (Root ((Left ((First (tree))))))) ” 
  &&  “ ((Root ((Right (tree)))) = (Root ((Right ((First (tree))))))) ”
  &&  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
).

Definition fixup_rb_entail_wit_3_2_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (0 <= (Color ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (Present (First (tree)) ) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (h = (Root ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Key (tree)) = (Key ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Color (tree)) = (Color ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_7 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left ((First (tree))))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_8 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right ((First (tree))))))) ”
.

Definition fixup_rb_entail_wit_3_2_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_entail_wit_3_3 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ ((Key (tree)) = (Key ((First (tree))))) ” 
  &&  “ ((Color (tree)) = (Color ((First (tree))))) ” 
  &&  “ ((Root ((Left (tree)))) = (Root ((Left ((First (tree))))))) ” 
  &&  “ ((Root ((Right (tree)))) = (Root ((Right ((First (tree))))))) ”
  &&  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
).

Definition fixup_rb_entail_wit_3_3_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color ((First (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (0 <= (Color ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Present (First (tree)) ) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h = (Root ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Key (tree)) = (Key ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Color (tree)) = (Color ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_7 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left ((First (tree))))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_8 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right ((First (tree))))))) ”
.

Definition fixup_rb_entail_wit_3_3_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Left (tree)) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Right (tree)) retval )) (PreH5 : (h = (Root (tree)))) (PreH6 : (Present tree )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_entail_wit_4 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH3 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH4 : (Present (Left ((First (tree)))) )) (PreH5 : (0 <= (Root ((Left ((First (tree)))))))) (PreH6 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH7 : (0 <= (Color ((Left ((First (tree)))))))) (PreH8 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH9 : (retval <> 0)) (PreH10 : (RedFlag (Left ((First (tree)))) retval )) (PreH11 : (h = (Root ((First (tree)))))) (PreH12 : (Present (First (tree)) )) (PreH13 : (0 <= h)) (PreH14 : (h <= INT_MAX)) (PreH15 : (0 <= (Color ((First (tree)))))) (PreH16 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((Second (tree)) = (RotateRight ((First (tree))))) ”
  &&  (HeapTree nodes_pre (First (tree)) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH7 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH8 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH9 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH10 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH11 : ((Color ((First (tree)))) >= INT_MIN)) (PreH12 : ((Key ((First (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH14 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH15 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH16 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH17 : (retval_3 <> 0)) (PreH18 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH19 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH20 : (Present (Left ((First (tree)))) )) (PreH21 : (0 <= (Root ((Left ((First (tree)))))))) (PreH22 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH23 : (0 <= (Color ((Left ((First (tree)))))))) (PreH24 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH25 : (retval <> 0)) (PreH26 : (RedFlag (Left ((First (tree)))) retval )) (PreH27 : (h = (Root ((First (tree)))))) (PreH28 : (Present (First (tree)) )) (PreH29 : (0 <= h)) (PreH30 : (h <= INT_MAX)) (PreH31 : (0 <= (Color ((First (tree)))))) (PreH32 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Second (tree)) = (RotateRight ((First (tree))))) ”
  &&  (HeapTree nodes_pre (First (tree)) )
).

Definition fixup_rb_entail_wit_4_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH7 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH8 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH9 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH10 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH11 : ((Color ((First (tree)))) >= INT_MIN)) (PreH12 : ((Key ((First (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH14 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH15 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH16 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH17 : (retval_3 <> 0)) (PreH18 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH19 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH20 : (Present (Left ((First (tree)))) )) (PreH21 : (0 <= (Root ((Left ((First (tree)))))))) (PreH22 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH23 : (0 <= (Color ((Left ((First (tree)))))))) (PreH24 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH25 : (retval <> 0)) (PreH26 : (RedFlag (Left ((First (tree)))) retval )) (PreH27 : (h = (Root ((First (tree)))))) (PreH28 : (Present (First (tree)) )) (PreH29 : (0 <= h)) (PreH30 : (h <= INT_MAX)) (PreH31 : (0 <= (Color ((First (tree)))))) (PreH32 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Second (tree)) = (RotateRight ((First (tree))))) ”
.

Definition fixup_rb_entail_wit_4_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH7 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH8 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH9 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH10 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH11 : ((Color ((First (tree)))) >= INT_MIN)) (PreH12 : ((Key ((First (tree)))) >= INT_MIN)) (PreH13 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH14 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH15 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH16 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH17 : (retval_3 <> 0)) (PreH18 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH19 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH20 : (Present (Left ((First (tree)))) )) (PreH21 : (0 <= (Root ((Left ((First (tree)))))))) (PreH22 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH23 : (0 <= (Color ((Left ((First (tree)))))))) (PreH24 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH25 : (retval <> 0)) (PreH26 : (RedFlag (Left ((First (tree)))) retval )) (PreH27 : (h = (Root ((First (tree)))))) (PreH28 : (Present (First (tree)) )) (PreH29 : (0 <= h)) (PreH30 : (h <= INT_MAX)) (PreH31 : (0 <= (Color ((First (tree)))))) (PreH32 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  (HeapTree nodes_pre (First (tree)) )
.

Definition fixup_rb_entail_wit_5_1 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (retval = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ ((Color ((Second (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (retval = (Root ((Second (tree))))) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
).

Definition fixup_rb_entail_wit_5_1_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (0 <= (Color ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (retval <= INT_MAX) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (0 <= retval) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (Present (Second (tree)) ) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  “ (retval = (Root ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_1_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = (Root ((RotateRight ((First (tree)))))))) (PreH2 : (h = (Root ((First (tree)))))) (PreH3 : (Present (First (tree)) )) (PreH4 : (0 <= h)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (RotateRight ((First (tree)))) )
|--
  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
.

Definition fixup_rb_entail_wit_5_2 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ ((Color ((Second (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (h = (Root ((Second (tree))))) ” 
  &&  “ ((Key ((First (tree)))) = (Key ((Second (tree))))) ” 
  &&  “ ((Color ((First (tree)))) = (Color ((Second (tree))))) ” 
  &&  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((Second (tree))))))) ” 
  &&  “ ((Root ((Right ((First (tree)))))) = (Root ((Right ((Second (tree))))))) ”
  &&  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
).

Definition fixup_rb_entail_wit_5_2_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (0 <= (Color ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (Present (Second (tree)) ) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (h = (Root ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Key ((First (tree)))) = (Key ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((First (tree)))) = (Color ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_7 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((Second (tree))))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_8 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Right ((First (tree)))))) = (Root ((Right ((Second (tree))))))) ”
.

Definition fixup_rb_entail_wit_5_2_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
.

Definition fixup_rb_entail_wit_5_3 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = 0)) (PreH2 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH3 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH4 : (Present (Left ((First (tree)))) )) (PreH5 : (0 <= (Root ((Left ((First (tree)))))))) (PreH6 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH7 : (0 <= (Color ((Left ((First (tree)))))))) (PreH8 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH9 : (retval <> 0)) (PreH10 : (RedFlag (Left ((First (tree)))) retval )) (PreH11 : (h = (Root ((First (tree)))))) (PreH12 : (Present (First (tree)) )) (PreH13 : (0 <= h)) (PreH14 : (h <= INT_MAX)) (PreH15 : (0 <= (Color ((First (tree)))))) (PreH16 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ ((Color ((Second (tree)))) <= 1) ”
  &&  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (h = (Root ((Second (tree))))) ” 
  &&  “ ((Key ((First (tree)))) = (Key ((Second (tree))))) ” 
  &&  “ ((Color ((First (tree)))) = (Color ((Second (tree))))) ” 
  &&  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((Second (tree))))))) ” 
  &&  “ ((Root ((Right ((First (tree)))))) = (Root ((Right ((Second (tree))))))) ”
  &&  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
).

Definition fixup_rb_entail_wit_5_3_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((Second (tree)))) <= 1) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (0 <= (Color ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_3 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (Present (Second (tree)) ) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_4 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (h = (Root ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_5 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Key ((First (tree)))) = (Key ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_6 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Color ((First (tree)))) = (Color ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_7 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((Second (tree))))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_8 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Right ((First (tree)))))) = (Root ((Right ((Second (tree))))))) ”
.

Definition fixup_rb_entail_wit_5_3_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((Root ((Right ((Left ((First (tree)))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Left ((First (tree)))))))) <= INT_MAX)) (PreH3 : ((Color ((Left ((First (tree)))))) <= INT_MAX)) (PreH4 : ((Key ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Left ((First (tree)))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Left ((First (tree)))))))) >= INT_MIN)) (PreH7 : ((Color ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Key ((Left ((First (tree)))))) >= INT_MIN)) (PreH9 : (retval_3 = 0)) (PreH10 : (RedFlag (Left ((Left ((First (tree)))))) retval_3 )) (PreH11 : (retval_2 = (Root ((Left ((Left ((First (tree)))))))))) (PreH12 : (Present (Left ((First (tree)))) )) (PreH13 : (0 <= (Root ((Left ((First (tree)))))))) (PreH14 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH15 : (0 <= (Color ((Left ((First (tree)))))))) (PreH16 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH17 : (retval <> 0)) (PreH18 : (RedFlag (Left ((First (tree)))) retval )) (PreH19 : (h = (Root ((First (tree)))))) (PreH20 : (Present (First (tree)) )) (PreH21 : (0 <= h)) (PreH22 : (h <= INT_MAX)) (PreH23 : (0 <= (Color ((First (tree)))))) (PreH24 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
.

Definition fixup_rb_entail_wit_6 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Left ((Second (tree)))) retval )) (PreH5 : (h = (Root ((Second (tree)))))) (PreH6 : (Present (Second (tree)) )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color ((Second (tree)))))) (PreH10 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((Fixup (tree)) = (FlipColors ((Second (tree))))) ”
  &&  (HeapTree nodes_pre (Second (tree)) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 <> 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ ((Fixup (tree)) = (FlipColors ((Second (tree))))) ”
  &&  (HeapTree nodes_pre (Second (tree)) )
).

Definition fixup_rb_entail_wit_6_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 <> 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ ((Fixup (tree)) = (FlipColors ((Second (tree))))) ”
.

Definition fixup_rb_entail_wit_6_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 <> 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  (HeapTree nodes_pre (Second (tree)) )
.

Definition fixup_rb_return_wit_1 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  (HeapTree nodes_pre (FlipColors ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  (HeapTree nodes_pre (FlipColors ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
).

Definition fixup_rb_return_wit_1_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  (HeapTree nodes_pre (FlipColors ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
.

Definition fixup_rb_return_wit_1_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  (HeapTree nodes_pre (FlipColors ((Second (tree)))) )
|--
  (HeapTree nodes_pre (Fixup (tree)) )
.

Definition fixup_rb_return_wit_2 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (RedFlag (Left ((Second (tree)))) retval )) (PreH3 : (h = (Root ((Second (tree)))))) (PreH4 : (Present (Second (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((Second (tree)))))) (PreH8 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval = 0)) (PreH10 : (RedFlag (Left ((Second (tree)))) retval )) (PreH11 : (h = (Root ((Second (tree)))))) (PreH12 : (Present (Second (tree)) )) (PreH13 : (0 <= h)) (PreH14 : (h <= INT_MAX)) (PreH15 : (0 <= (Color ((Second (tree)))))) (PreH16 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
).

Definition fixup_rb_return_wit_2_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval = 0)) (PreH10 : (RedFlag (Left ((Second (tree)))) retval )) (PreH11 : (h = (Root ((Second (tree)))))) (PreH12 : (Present (Second (tree)) )) (PreH13 : (0 <= h)) (PreH14 : (h <= INT_MAX)) (PreH15 : (0 <= (Color ((Second (tree)))))) (PreH16 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ (h = (Root ((Fixup (tree))))) ”
.

Definition fixup_rb_return_wit_2_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval = 0)) (PreH10 : (RedFlag (Left ((Second (tree)))) retval )) (PreH11 : (h = (Root ((Second (tree)))))) (PreH12 : (Present (Second (tree)) )) (PreH13 : (0 <= h)) (PreH14 : (h <= INT_MAX)) (PreH15 : (0 <= (Color ((Second (tree)))))) (PreH16 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  (HeapTree nodes_pre (Fixup (tree)) )
.

Definition fixup_rb_return_wit_3 := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH3 : (retval <> 0)) (PreH4 : (RedFlag (Left ((Second (tree)))) retval )) (PreH5 : (h = (Root ((Second (tree)))))) (PreH6 : (Present (Second (tree)) )) (PreH7 : (0 <= h)) (PreH8 : (h <= INT_MAX)) (PreH9 : (0 <= (Color ((Second (tree)))))) (PreH10 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ (h = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
).

Definition fixup_rb_return_wit_3_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  “ (h = (Root ((Fixup (tree))))) ”
.

Definition fixup_rb_return_wit_3_split_goal_spatial := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (retval_2: Z) (PreH1 : ((Root ((Right ((Second (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Second (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((Second (tree)))) <= INT_MAX)) (PreH4 : ((Key ((Second (tree)))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Second (tree)))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Second (tree)))))) >= INT_MIN)) (PreH7 : ((Color ((Second (tree)))) >= INT_MIN)) (PreH8 : ((Key ((Second (tree)))) >= INT_MIN)) (PreH9 : (retval_2 = 0)) (PreH10 : (RedFlag (Right ((Second (tree)))) retval_2 )) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((Second (tree)))) retval )) (PreH13 : (h = (Root ((Second (tree)))))) (PreH14 : (Present (Second (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((Second (tree)))))) (PreH18 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
|--
  (HeapTree nodes_pre (Fixup (tree)) )
.

Definition fixup_rb_return_wit_4 := 
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((Fixup (tree))))) ”
  &&  (HeapTree nodes_pre (Fixup (tree)) )
).

Definition fixup_rb_return_wit_4_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h_pre = (Root ((Fixup (tree))))) ”
.

Definition fixup_rb_return_wit_4_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (Fixup (tree)) )
.

Definition fixup_rb_partial_solve_wit_1_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ”
.

Definition fixup_rb_partial_solve_wit_1_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color (tree)))) (PreH6 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (h = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
.

Definition fixup_rb_partial_solve_wit_1 := fixup_rb_partial_solve_wit_1_pure -> fixup_rb_partial_solve_wit_1_aux.

Definition fixup_rb_partial_solve_wit_2_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ”
.

Definition fixup_rb_partial_solve_wit_2_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Right (tree)) retval )) (PreH3 : (h = (Root (tree)))) (PreH4 : (Present tree )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color (tree)))) (PreH8 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (RedFlag (Right (tree)) retval ) ” 
  &&  “ (h = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
.

Definition fixup_rb_partial_solve_wit_2 := fixup_rb_partial_solve_wit_2_pure -> fixup_rb_partial_solve_wit_2_aux.

Definition fixup_rb_partial_solve_wit_3_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((First (tree)) = (RotateLeft (tree)))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (HeapTree nodes_pre tree )
|--
  “ (h = (Root (tree))) ”
.

Definition fixup_rb_partial_solve_wit_3_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root (tree)))) (PreH2 : (Present tree )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((First (tree)) = (RotateLeft (tree)))) ,
  (HeapTree nodes_pre tree )
|--
  “ (h = (Root (tree))) ” 
  &&  “ (h = (Root (tree))) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((First (tree)) = (RotateLeft (tree))) ”
  &&  (HeapTree nodes_pre tree )
.

Definition fixup_rb_partial_solve_wit_3 := fixup_rb_partial_solve_wit_3_pure -> fixup_rb_partial_solve_wit_3_aux.

Definition fixup_rb_partial_solve_wit_4_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((First (tree)))))) (PreH2 : (Present (First (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color ((First (tree)))))) (PreH6 : ((Color ((First (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((First (tree))))))) ”
.

Definition fixup_rb_partial_solve_wit_4_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((First (tree)))))) (PreH2 : (Present (First (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color ((First (tree)))))) (PreH6 : ((Color ((First (tree)))) <= 1)) ,
  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((First (tree))))))) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_partial_solve_wit_4 := fixup_rb_partial_solve_wit_4_pure -> fixup_rb_partial_solve_wit_4_aux.

Definition fixup_rb_partial_solve_wit_5_pure := 
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((First (tree))))))) ” 
  &&  “ (Present (Left ((First (tree)))) ) ” 
  &&  “ ((Root ((Left ((First (tree)))))) <= INT_MAX) ” 
  &&  “ (0 <= (Root ((Left ((First (tree))))))) ”
) \/
(
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH7 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Color ((First (tree)))) >= INT_MIN)) (PreH9 : ((Key ((First (tree)))) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((First (tree)))) retval )) (PreH13 : (h = (Root ((First (tree)))))) (PreH14 : (Present (First (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((First (tree)))))) (PreH18 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (0 <= (Root ((Left ((First (tree))))))) ” 
  &&  “ (Present (Left ((First (tree)))) ) ”
).

Definition fixup_rb_partial_solve_wit_5_pure_split_goal_1 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH7 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Color ((First (tree)))) >= INT_MIN)) (PreH9 : ((Key ((First (tree)))) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((First (tree)))) retval )) (PreH13 : (h = (Root ((First (tree)))))) (PreH14 : (Present (First (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((First (tree)))))) (PreH18 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (0 <= (Root ((Left ((First (tree))))))) ”
.

Definition fixup_rb_partial_solve_wit_5_pure_split_goal_2 := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : ((Root ((Right ((First (tree)))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH3 : ((Color ((First (tree)))) <= INT_MAX)) (PreH4 : ((Key ((First (tree)))) <= INT_MAX)) (PreH5 : (h <= INT_MAX)) (PreH6 : ((Root ((Right ((First (tree)))))) >= INT_MIN)) (PreH7 : ((Root ((Left ((First (tree)))))) >= INT_MIN)) (PreH8 : ((Color ((First (tree)))) >= INT_MIN)) (PreH9 : ((Key ((First (tree)))) >= INT_MIN)) (PreH10 : (h >= INT_MIN)) (PreH11 : (retval <> 0)) (PreH12 : (RedFlag (Left ((First (tree)))) retval )) (PreH13 : (h = (Root ((First (tree)))))) (PreH14 : (Present (First (tree)) )) (PreH15 : (0 <= h)) (PreH16 : (h <= INT_MAX)) (PreH17 : (0 <= (Color ((First (tree)))))) (PreH18 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (Present (Left ((First (tree)))) ) ”
.

Definition fixup_rb_partial_solve_wit_5_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Left ((First (tree)))) retval )) (PreH3 : (h = (Root ((First (tree)))))) (PreH4 : (Present (First (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((First (tree)))))) (PreH8 : ((Color ((First (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ ((Root ((Left ((First (tree)))))) = (Root ((Left ((First (tree))))))) ” 
  &&  “ (Present (Left ((First (tree)))) ) ” 
  &&  “ ((Root ((Left ((First (tree)))))) <= INT_MAX) ” 
  &&  “ (0 <= (Root ((Left ((First (tree))))))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (RedFlag (Left ((First (tree)))) retval ) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  (HeapTree nodes_pre (Left ((First (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_partial_solve_wit_5 := fixup_rb_partial_solve_wit_5_pure -> fixup_rb_partial_solve_wit_5_aux.

Definition fixup_rb_partial_solve_wit_6_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Root ((Left ((Left ((First (tree)))))))))) (PreH2 : (Present (Left ((First (tree)))) )) (PreH3 : (0 <= (Root ((Left ((First (tree)))))))) (PreH4 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : (0 <= (Color ((Left ((First (tree)))))))) (PreH6 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH7 : (retval_2 <> 0)) (PreH8 : (RedFlag (Left ((First (tree)))) retval_2 )) (PreH9 : (h = (Root ((First (tree)))))) (PreH10 : (Present (First (tree)) )) (PreH11 : (0 <= h)) (PreH12 : (h <= INT_MAX)) (PreH13 : (0 <= (Color ((First (tree)))))) (PreH14 : ((Color ((First (tree)))) <= 1)) ,
  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (retval = (Root ((Left ((Left ((First (tree))))))))) ”
.

Definition fixup_rb_partial_solve_wit_6_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Root ((Left ((Left ((First (tree)))))))))) (PreH2 : (Present (Left ((First (tree)))) )) (PreH3 : (0 <= (Root ((Left ((First (tree)))))))) (PreH4 : ((Root ((Left ((First (tree)))))) <= INT_MAX)) (PreH5 : (0 <= (Color ((Left ((First (tree)))))))) (PreH6 : ((Color ((Left ((First (tree)))))) <= 1)) (PreH7 : (retval_2 <> 0)) (PreH8 : (RedFlag (Left ((First (tree)))) retval_2 )) (PreH9 : (h = (Root ((First (tree)))))) (PreH10 : (Present (First (tree)) )) (PreH11 : (0 <= h)) (PreH12 : (h <= INT_MAX)) (PreH13 : (0 <= (Color ((First (tree)))))) (PreH14 : ((Color ((First (tree)))) <= 1)) ,
  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
|--
  “ (retval = (Root ((Left ((Left ((First (tree))))))))) ” 
  &&  “ (retval = (Root ((Left ((Left ((First (tree))))))))) ” 
  &&  “ (Present (Left ((First (tree)))) ) ” 
  &&  “ (0 <= (Root ((Left ((First (tree))))))) ” 
  &&  “ ((Root ((Left ((First (tree)))))) <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Left ((First (tree))))))) ” 
  &&  “ ((Color ((Left ((First (tree)))))) <= 1) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (RedFlag (Left ((First (tree)))) retval_2 ) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((First (tree))))) ” 
  &&  “ ((Color ((First (tree)))) <= 1) ”
  &&  (HeapTree nodes_pre (Left ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Left ((First (tree)))))))))
  **  ((&(((nodes_pre + ((Root ((Left ((First (tree)))))) * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Left ((First (tree)))))))))
  **  (HeapTree nodes_pre (Right ((Left ((First (tree)))))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((First (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((First (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((First (tree)))))))
  **  (HeapTree nodes_pre (Right ((First (tree)))) )
.

Definition fixup_rb_partial_solve_wit_6 := fixup_rb_partial_solve_wit_6_pure -> fixup_rb_partial_solve_wit_6_aux.

Definition fixup_rb_partial_solve_wit_7_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((First (tree)))))) (PreH2 : (Present (First (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (HeapTree nodes_pre (First (tree)) )
|--
  “ (h = (Root ((First (tree))))) ”
.

Definition fixup_rb_partial_solve_wit_7_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((First (tree)))))) (PreH2 : (Present (First (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Second (tree)) = (RotateRight ((First (tree)))))) ,
  (HeapTree nodes_pre (First (tree)) )
|--
  “ (h = (Root ((First (tree))))) ” 
  &&  “ (h = (Root ((First (tree))))) ” 
  &&  “ (Present (First (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((Second (tree)) = (RotateRight ((First (tree))))) ”
  &&  (HeapTree nodes_pre (First (tree)) )
.

Definition fixup_rb_partial_solve_wit_7 := fixup_rb_partial_solve_wit_7_pure -> fixup_rb_partial_solve_wit_7_aux.

Definition fixup_rb_partial_solve_wit_8_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color ((Second (tree)))))) (PreH6 : ((Color ((Second (tree)))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ ((Root ((Left ((Second (tree)))))) = (Root ((Left ((Second (tree))))))) ”
.

Definition fixup_rb_partial_solve_wit_8_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : (0 <= (Color ((Second (tree)))))) (PreH6 : ((Color ((Second (tree)))) <= 1)) ,
  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ ((Root ((Left ((Second (tree)))))) = (Root ((Left ((Second (tree))))))) ” 
  &&  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ ((Color ((Second (tree)))) <= 1) ”
  &&  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
.

Definition fixup_rb_partial_solve_wit_8 := fixup_rb_partial_solve_wit_8_pure -> fixup_rb_partial_solve_wit_8_aux.

Definition fixup_rb_partial_solve_wit_9_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Left ((Second (tree)))) retval )) (PreH3 : (h = (Root ((Second (tree)))))) (PreH4 : (Present (Second (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((Second (tree)))))) (PreH8 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ ((Root ((Right ((Second (tree)))))) = (Root ((Right ((Second (tree))))))) ”
.

Definition fixup_rb_partial_solve_wit_9_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (RedFlag (Left ((Second (tree)))) retval )) (PreH3 : (h = (Root ((Second (tree)))))) (PreH4 : (Present (Second (tree)) )) (PreH5 : (0 <= h)) (PreH6 : (h <= INT_MAX)) (PreH7 : (0 <= (Color ((Second (tree)))))) (PreH8 : ((Color ((Second (tree)))) <= 1)) ,
  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
  **  (HeapTree nodes_pre (Right ((Second (tree)))) )
|--
  “ ((Root ((Right ((Second (tree)))))) = (Root ((Right ((Second (tree))))))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (RedFlag (Left ((Second (tree)))) retval ) ” 
  &&  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Second (tree))))) ” 
  &&  “ ((Color ((Second (tree)))) <= 1) ”
  &&  (HeapTree nodes_pre (Right ((Second (tree)))) )
  **  (HeapTree nodes_pre (Left ((Second (tree)))) )
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Second (tree)))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Second (tree)))))))
  **  ((&(((nodes_pre + (h * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Second (tree)))))))
.

Definition fixup_rb_partial_solve_wit_9 := fixup_rb_partial_solve_wit_9_pure -> fixup_rb_partial_solve_wit_9_aux.

Definition fixup_rb_partial_solve_wit_10_pure := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  (HeapTree nodes_pre (Second (tree)) )
|--
  “ (h = (Root ((Second (tree))))) ”
.

Definition fixup_rb_partial_solve_wit_10_aux := 
forall (nodes_pre: Z) (tree: Tree) (h: Z) (PreH1 : (h = (Root ((Second (tree)))))) (PreH2 : (Present (Second (tree)) )) (PreH3 : (0 <= h)) (PreH4 : (h <= INT_MAX)) (PreH5 : ((Fixup (tree)) = (FlipColors ((Second (tree)))))) ,
  (HeapTree nodes_pre (Second (tree)) )
|--
  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (h = (Root ((Second (tree))))) ” 
  &&  “ (Present (Second (tree)) ) ” 
  &&  “ (0 <= h) ” 
  &&  “ (h <= INT_MAX) ” 
  &&  “ ((Fixup (tree)) = (FlipColors ((Second (tree))))) ”
  &&  (HeapTree nodes_pre (Second (tree)) )
.

Definition fixup_rb_partial_solve_wit_10 := fixup_rb_partial_solve_wit_10_pure -> fixup_rb_partial_solve_wit_10_aux.

(*----- Function llrbt_insert_node -----*)

Definition llrbt_insert_node_safety_wit_1 := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre = (Root (tree)))) (PreH2 : (0 <= fresh)) (PreH3 : (fresh < limit)) (PreH4 : (limit <= INT_MAX)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (HeapTree nodes_pre tree )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition llrbt_insert_node_safety_wit_2 := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (HeapTree nodes_pre tree )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition llrbt_insert_node_entail_wit_1 := 
(
forall (used_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (h_pre = (Root (tree))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
) \/
(
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ”
  &&  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
).

Definition llrbt_insert_node_entail_wit_1_split_goal_1 := 
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition llrbt_insert_node_entail_wit_1_split_goal_2 := 
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  “ (0 <= (Color (tree))) ”
.

Definition llrbt_insert_node_entail_wit_1_split_goal_3 := 
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  “ (h_pre <= INT_MAX) ”
.

Definition llrbt_insert_node_entail_wit_1_split_goal_4 := 
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  “ (Present tree ) ”
.

Definition llrbt_insert_node_entail_wit_1_split_goal_spatial := 
forall (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre >= 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  (Pool nodes_pre fresh limit )
|--
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
.

Definition llrbt_insert_node_entail_wit_2_1 := 
(
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH2 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH3 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH4 : (val_pre < (Key (tree)))) (PreH5 : (h_pre = (Root (tree)))) (PreH6 : (0 <= fresh)) (PreH7 : (fresh < limit)) (PreH8 : (limit <= INT_MAX)) (PreH9 : (Present tree )) (PreH10 : (0 <= h_pre)) (PreH11 : (h_pre <= INT_MAX)) (PreH12 : (0 <= (Color (tree)))) (PreH13 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance ((Left (tree))) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
) \/
(
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ ((Advance ((Left (tree))) (val_pre) (fresh)) = (Advance (tree) (val_pre) (fresh))) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
).

Definition llrbt_insert_node_entail_wit_2_1_split_goal_1 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
.

Definition llrbt_insert_node_entail_wit_2_1_split_goal_2 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_1_split_goal_3 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_entail_wit_2_1_split_goal_4 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Advance ((Left (tree))) (val_pre) (fresh)) = (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_1_split_goal_spatial := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : (retval >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Left (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Left (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Left (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre < (Key (tree)))) (PreH13 : (h_pre = (Root (tree)))) (PreH14 : (0 <= fresh)) (PreH15 : (fresh < limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : (Present tree )) (PreH18 : (0 <= h_pre)) (PreH19 : (h_pre <= INT_MAX)) (PreH20 : (0 <= (Color (tree)))) (PreH21 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Left (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Left (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_entail_wit_2_2 := 
(
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH2 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH3 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH4 : (val_pre > (Key (tree)))) (PreH5 : (val_pre >= (Key (tree)))) (PreH6 : (h_pre = (Root (tree)))) (PreH7 : (0 <= fresh)) (PreH8 : (fresh < limit)) (PreH9 : (limit <= INT_MAX)) (PreH10 : (Present tree )) (PreH11 : (0 <= h_pre)) (PreH12 : (h_pre <= INT_MAX)) (PreH13 : (0 <= (Color (tree)))) (PreH14 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance ((Right (tree))) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
) \/
(
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ ((Advance ((Right (tree))) (val_pre) (fresh)) = (Advance (tree) (val_pre) (fresh))) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
).

Definition llrbt_insert_node_entail_wit_2_2_split_goal_1 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
.

Definition llrbt_insert_node_entail_wit_2_2_split_goal_2 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_2_split_goal_3 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_entail_wit_2_2_split_goal_4 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Advance ((Right (tree))) (val_pre) (fresh)) = (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_2_split_goal_spatial := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : (retval >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (retval = (Root ((Insert ((Right (tree))) (val_pre) (fresh)))))) (PreH10 : (fresh <= (Advance ((Right (tree))) (val_pre) (fresh)))) (PreH11 : ((Advance ((Right (tree))) (val_pre) (fresh)) <= (fresh + 1 ))) (PreH12 : (val_pre > (Key (tree)))) (PreH13 : (val_pre >= (Key (tree)))) (PreH14 : (h_pre = (Root (tree)))) (PreH15 : (0 <= fresh)) (PreH16 : (fresh < limit)) (PreH17 : (limit <= INT_MAX)) (PreH18 : (Present tree )) (PreH19 : (0 <= h_pre)) (PreH20 : (h_pre <= INT_MAX)) (PreH21 : (0 <= (Color (tree)))) (PreH22 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Insert ((Right (tree))) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance ((Right (tree))) (val_pre) (fresh)) limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> retval)
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_entail_wit_2_3 := 
(
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (val_pre <= (Key (tree)))) (PreH2 : (val_pre >= (Key (tree)))) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) (PreH7 : (Present tree )) (PreH8 : (0 <= h_pre)) (PreH9 : (h_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
) \/
(
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (fresh = (Advance (tree) (val_pre) (fresh))) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
).

Definition llrbt_insert_node_entail_wit_2_3_split_goal_1 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
.

Definition llrbt_insert_node_entail_wit_2_3_split_goal_2 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_3_split_goal_3 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_entail_wit_2_3_split_goal_4 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  “ (fresh = (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_entail_wit_2_3_split_goal_spatial := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (val_pre <= (Key (tree)))) (PreH10 : (val_pre >= (Key (tree)))) (PreH11 : (h_pre = (Root (tree)))) (PreH12 : (0 <= fresh)) (PreH13 : (fresh < limit)) (PreH14 : (limit <= INT_MAX)) (PreH15 : (Present tree )) (PreH16 : (0 <= h_pre)) (PreH17 : (h_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  (Pool nodes_pre fresh limit )
|--
  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_return_wit_1 := 
(
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Fixup ((Prepared (tree) (val_pre) (fresh)))))))) (PreH2 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH7 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  (HeapTree nodes_pre (Fixup ((Prepared (tree) (val_pre) (fresh)))) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  “ (retval = (Root ((Insert (tree) (val_pre) (fresh))))) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
) \/
(
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Fixup ((Prepared (tree) (val_pre) (fresh)))))))) (PreH2 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH7 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  (HeapTree nodes_pre (Fixup ((Prepared (tree) (val_pre) (fresh)))) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  “ (retval = (Root ((Insert (tree) (val_pre) (fresh))))) ”
  &&  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
).

Definition llrbt_insert_node_return_wit_1_split_goal_1 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Fixup ((Prepared (tree) (val_pre) (fresh)))))))) (PreH2 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH7 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  (HeapTree nodes_pre (Fixup ((Prepared (tree) (val_pre) (fresh)))) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  “ (retval = (Root ((Insert (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_return_wit_1_split_goal_spatial := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = (Root ((Fixup ((Prepared (tree) (val_pre) (fresh)))))))) (PreH2 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH7 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  (HeapTree nodes_pre (Fixup ((Prepared (tree) (val_pre) (fresh)))) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_return_wit_2 := 
(
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  ((used_pre) # Int  |-> (fresh + 1 ))
  **  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ (retval = (Root ((Insert (tree) (val_pre) (fresh))))) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
) \/
(
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ (fresh = (Root ((Insert (tree) (val_pre) (fresh))))) ” 
  &&  “ ((fresh + 1 ) = (Advance (tree) (val_pre) (fresh))) ”
  &&  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
).

Definition llrbt_insert_node_return_wit_2_split_goal_1 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
.

Definition llrbt_insert_node_return_wit_2_split_goal_2 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_return_wit_2_split_goal_3 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ (fresh = (Root ((Insert (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_return_wit_2_split_goal_4 := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  “ ((fresh + 1 ) = (Advance (tree) (val_pre) (fresh))) ”
.

Definition llrbt_insert_node_return_wit_2_split_goal_spatial := 
forall (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (retval: Z) (PreH1 : (retval = fresh)) (PreH2 : (h_pre < 0)) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre (Node (fresh) (val_pre) (1) (Empty) (Empty)) )
  **  (Pool nodes_pre (fresh + 1 ) limit )
  **  (HeapTree nodes_pre tree )
|--
  (HeapTree nodes_pre (Insert (tree) (val_pre) (fresh)) )
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_partial_solve_wit_1_pure := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (HeapTree nodes_pre tree )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ”
.

Definition llrbt_insert_node_partial_solve_wit_1_aux := 
forall (used_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre < 0)) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) ,
  (HeapTree nodes_pre tree )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (h_pre < 0) ” 
  &&  “ (h_pre = (Root (tree))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ”
  &&  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
  **  (HeapTree nodes_pre tree )
.

Definition llrbt_insert_node_partial_solve_wit_1 := llrbt_insert_node_partial_solve_wit_1_pure -> llrbt_insert_node_partial_solve_wit_1_aux.

Definition llrbt_insert_node_partial_solve_wit_2_pure := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (val_pre < (Key (tree)))) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (Present tree )) (PreH7 : (0 <= h_pre)) (PreH8 : (h_pre <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ”
.

Definition llrbt_insert_node_partial_solve_wit_2_aux := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (val_pre < (Key (tree)))) (PreH2 : (h_pre = (Root (tree)))) (PreH3 : (0 <= fresh)) (PreH4 : (fresh < limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : (Present tree )) (PreH7 : (0 <= h_pre)) (PreH8 : (h_pre <= INT_MAX)) (PreH9 : (0 <= (Color (tree)))) (PreH10 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (val_pre < (Key (tree))) ” 
  &&  “ (h_pre = (Root (tree))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Left (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition llrbt_insert_node_partial_solve_wit_2 := llrbt_insert_node_partial_solve_wit_2_pure -> llrbt_insert_node_partial_solve_wit_2_aux.

Definition llrbt_insert_node_partial_solve_wit_3_pure := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (val_pre > (Key (tree)))) (PreH2 : (val_pre >= (Key (tree)))) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) (PreH7 : (Present tree )) (PreH8 : (0 <= h_pre)) (PreH9 : (h_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ”
.

Definition llrbt_insert_node_partial_solve_wit_3_aux := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (val_pre > (Key (tree)))) (PreH2 : (val_pre >= (Key (tree)))) (PreH3 : (h_pre = (Root (tree)))) (PreH4 : (0 <= fresh)) (PreH5 : (fresh < limit)) (PreH6 : (limit <= INT_MAX)) (PreH7 : (Present tree )) (PreH8 : (0 <= h_pre)) (PreH9 : (h_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (val_pre > (Key (tree))) ” 
  &&  “ (val_pre >= (Key (tree))) ” 
  &&  “ (h_pre = (Root (tree))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= h_pre) ” 
  &&  “ (h_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  ((used_pre) # Int  |-> fresh)
  **  (Pool nodes_pre fresh limit )
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (h_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
.

Definition llrbt_insert_node_partial_solve_wit_3 := llrbt_insert_node_partial_solve_wit_3_pure -> llrbt_insert_node_partial_solve_wit_3_aux.

Definition llrbt_insert_node_partial_solve_wit_4_pure := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH2 : (0 <= fresh)) (PreH3 : (fresh < limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH6 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "h" ) )) # Int  |-> h_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ”
.

Definition llrbt_insert_node_partial_solve_wit_4_aux := 
forall (used_pre: Z) (val_pre: Z) (h_pre: Z) (nodes_pre: Z) (limit: Z) (fresh: Z) (tree: Tree) (PreH1 : (h_pre = (Root ((Prepared (tree) (val_pre) (fresh)))))) (PreH2 : (0 <= fresh)) (PreH3 : (fresh < limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : (fresh <= (Advance (tree) (val_pre) (fresh)))) (PreH6 : ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 ))) ,
  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
|--
  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (h_pre = (Root ((Prepared (tree) (val_pre) (fresh))))) ” 
  &&  “ (0 <= fresh) ” 
  &&  “ (fresh < limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ (fresh <= (Advance (tree) (val_pre) (fresh))) ” 
  &&  “ ((Advance (tree) (val_pre) (fresh)) <= (fresh + 1 )) ”
  &&  (HeapTree nodes_pre (Prepared (tree) (val_pre) (fresh)) )
  **  ((used_pre) # Int  |-> (Advance (tree) (val_pre) (fresh)))
  **  (Pool nodes_pre (Advance (tree) (val_pre) (fresh)) limit )
.

Definition llrbt_insert_node_partial_solve_wit_4 := llrbt_insert_node_partial_solve_wit_4_pure -> llrbt_insert_node_partial_solve_wit_4_aux.

(*----- Function preorder_rb_pairs -----*)

Definition preorder_rb_pairs_safety_wit_1 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  (HeapTree nodes_pre tree )
  **  ((len_pre) # Int  |-> start)
  **  (IntArray.full out_pre limit old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition preorder_rb_pairs_safety_wit_2 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth (start) ((Key (tree))) (old)) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> start)
|--
  “ ((start + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition preorder_rb_pairs_safety_wit_3 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth (start) ((Key (tree))) (old)) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> start)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition preorder_rb_pairs_safety_wit_4 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth ((start + 1 )) ((Color (tree))) ((Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
|--
  “ (((start + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((start + 1 ) + 1 )) ”
.

Definition preorder_rb_pairs_safety_wit_5 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth ((start + 1 )) ((Color (tree))) ((Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))) )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition preorder_rb_pairs_entail_wit_1 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
  **  ((len_pre) # Int  |-> start)
  **  (IntArray.full out_pre limit old )
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ (start < limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> start)
  **  (IntArray.full out_pre limit old )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Present tree ) ” 
  &&  “ (start < limit) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition preorder_rb_pairs_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ ((Color (tree)) <= 1) ”
.

Definition preorder_rb_pairs_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= (Color (tree))) ”
.

Definition preorder_rb_pairs_entail_wit_1_split_goal_3 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition preorder_rb_pairs_entail_wit_1_split_goal_4 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ (Present tree ) ”
.

Definition preorder_rb_pairs_entail_wit_1_split_goal_5 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  “ (start < limit) ”
.

Definition preorder_rb_pairs_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre >= 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition preorder_rb_pairs_entail_wit_2 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth (start) ((Key (tree))) (old)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ ((start + 1 ) < limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))) )
) \/
(
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  TT && emp 
|--
  “ ((start + 1 ) < limit) ” 
  &&  “ ((replace_Znth (start) ((Key (tree))) (old)) = (Written (old) (start) ((cons ((Key (tree))) ((@nil Z)))))) ”
  &&  emp
).

Definition preorder_rb_pairs_entail_wit_2_split_goal_1 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((start + 1 ) < limit)
.

Definition preorder_rb_pairs_entail_wit_2_split_goal_2 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((replace_Znth (start) ((Key (tree))) (old)) = (Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))
.

Definition preorder_rb_pairs_entail_wit_3 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (IntArray.full out_pre limit (replace_Znth ((start + 1 )) ((Color (tree))) ((Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 1 ) + 1 ))
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
) \/
(
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  TT && emp 
|--
  “ (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit) ” 
  &&  “ ((replace_Znth ((start + 1 )) ((Color (tree))) ((Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))) = (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))))) ”
  &&  emp
).

Definition preorder_rb_pairs_entail_wit_3_split_goal_1 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)
.

Definition preorder_rb_pairs_entail_wit_3_split_goal_2 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((replace_Znth ((start + 1 )) ((Color (tree))) ((Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))))) = (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))))
.

Definition preorder_rb_pairs_entail_wit_4 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))))) ((start + 2 )) ((Preorder ((Left (tree)))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
) \/
(
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  TT && emp 
|--
  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit) ” 
  &&  “ ((Written ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))))) ((start + 2 )) ((Preorder ((Left (tree)))))) = (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree))))))))) ”
  &&  emp
).

Definition preorder_rb_pairs_entail_wit_4_split_goal_1 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)
.

Definition preorder_rb_pairs_entail_wit_4_split_goal_2 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((Written ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))))) ((start + 2 )) ((Preorder ((Left (tree)))))) = (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))))
.

Definition preorder_rb_pairs_return_wit_1 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre < 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (HeapTree nodes_pre tree )
  **  ((len_pre) # Int  |-> start)
  **  (IntArray.full out_pre limit old )
|--
  (HeapTree nodes_pre tree )
  **  ((len_pre) # Int  |-> (start + (2 * (Count (tree)) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((Preorder (tree)))) )
) \/
(
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre < 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  TT && emp 
|--
  “ (start = (start + (2 * (Count (tree)) ) )) ” 
  &&  “ (old = (Written (old) (start) ((Preorder (tree))))) ”
  &&  emp
).

Definition preorder_rb_pairs_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre < 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (start = (start + (2 * (Count (tree)) ) ))
.

Definition preorder_rb_pairs_return_wit_1_split_goal_2 := 
forall (root_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre < 0)) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (0 <= start)) (PreH4 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH5 : (limit <= INT_MAX)) (PreH6 : ((Zlength (old)) = limit)) ,
  (old = (Written (old) (start) ((Preorder (tree)))))
.

Definition preorder_rb_pairs_return_wit_2 := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree))))))))) (((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ((Preorder ((Right (tree)))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  (HeapTree nodes_pre tree )
  **  ((len_pre) # Int  |-> (start + (2 * (Count (tree)) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((Preorder (tree)))) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (root_pre = (Root (tree)))) (PreH10 : (0 <= start)) (PreH11 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH12 : (limit <= INT_MAX)) (PreH13 : ((Zlength (old)) = limit)) (PreH14 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH15 : (Present tree )) (PreH16 : (0 <= root_pre)) (PreH17 : (root_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) = (start + (2 * (Count (tree)) ) )) ” 
  &&  “ ((Written ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree))))))))) (((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ((Preorder ((Right (tree)))))) = (Written (old) (start) ((Preorder (tree))))) ”
  &&  (HeapTree nodes_pre tree )
).

Definition preorder_rb_pairs_return_wit_2_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (root_pre = (Root (tree)))) (PreH10 : (0 <= start)) (PreH11 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH12 : (limit <= INT_MAX)) (PreH13 : ((Zlength (old)) = limit)) (PreH14 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH15 : (Present tree )) (PreH16 : (0 <= root_pre)) (PreH17 : (root_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) = (start + (2 * (Count (tree)) ) )) ”
.

Definition preorder_rb_pairs_return_wit_2_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (root_pre = (Root (tree)))) (PreH10 : (0 <= start)) (PreH11 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH12 : (limit <= INT_MAX)) (PreH13 : ((Zlength (old)) = limit)) (PreH14 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH15 : (Present tree )) (PreH16 : (0 <= root_pre)) (PreH17 : (root_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  “ ((Written ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree))))))))) (((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ((Preorder ((Right (tree)))))) = (Written (old) (start) ((Preorder (tree))))) ”
.

Definition preorder_rb_pairs_return_wit_2_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Color (tree)) <= INT_MAX)) (PreH4 : ((Key (tree)) <= INT_MAX)) (PreH5 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH6 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH7 : ((Color (tree)) >= INT_MIN)) (PreH8 : ((Key (tree)) >= INT_MIN)) (PreH9 : (root_pre = (Root (tree)))) (PreH10 : (0 <= start)) (PreH11 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH12 : (limit <= INT_MAX)) (PreH13 : ((Zlength (old)) = limit)) (PreH14 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH15 : (Present tree )) (PreH16 : (0 <= root_pre)) (PreH17 : (root_pre <= INT_MAX)) (PreH18 : (0 <= (Color (tree)))) (PreH19 : ((Color (tree)) <= 1)) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition preorder_rb_pairs_partial_solve_wit_1 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (start < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> start)
  **  (IntArray.full out_pre limit old )
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ (start < limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (((out_pre + (start * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out_pre start 0 limit old )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> start)
.

Definition preorder_rb_pairs_partial_solve_wit_2 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((start + 1 ) < limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))) )
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ ((start + 1 ) < limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (((out_pre + ((start + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out_pre (start + 1 ) 0 limit (Written (old) (start) ((cons ((Key (tree))) ((@nil Z))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 1 ))
.

Definition preorder_rb_pairs_partial_solve_wit_3_pure := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (0 <= (start + 2 )) ” 
  &&  “ (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))))) = limit) ”
) \/
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((start + 2 ) <= INT_MAX)) (PreH2 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH3 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH4 : ((Color (tree)) <= INT_MAX)) (PreH5 : ((Key (tree)) <= INT_MAX)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : ((start + 2 ) >= INT_MIN)) (PreH8 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH10 : ((Color (tree)) >= INT_MIN)) (PreH11 : ((Key (tree)) >= INT_MIN)) (PreH12 : (root_pre >= INT_MIN)) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (0 <= start)) (PreH15 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : ((Zlength (old)) = limit)) (PreH18 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH19 : (Present tree )) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (0 <= (Color (tree)))) (PreH23 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
|--
  “ ((Zlength ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))))) = limit) ”
).

Definition preorder_rb_pairs_partial_solve_wit_3_pure_split_goal_1 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : ((start + 2 ) <= INT_MAX)) (PreH2 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH3 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH4 : ((Color (tree)) <= INT_MAX)) (PreH5 : ((Key (tree)) <= INT_MAX)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : ((start + 2 ) >= INT_MIN)) (PreH8 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH10 : ((Color (tree)) >= INT_MIN)) (PreH11 : ((Key (tree)) >= INT_MIN)) (PreH12 : (root_pre >= INT_MIN)) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (0 <= start)) (PreH15 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : ((Zlength (old)) = limit)) (PreH18 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH19 : (Present tree )) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (0 <= (Color (tree)))) (PreH23 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
|--
  “ ((Zlength ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))))) = limit) ”
.

Definition preorder_rb_pairs_partial_solve_wit_3_aux := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (0 <= (start + 2 )) ” 
  &&  “ (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength ((Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))))) = limit) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Left (tree)) )
  **  ((len_pre) # Int  |-> (start + 2 ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z))))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition preorder_rb_pairs_partial_solve_wit_3 := preorder_rb_pairs_partial_solve_wit_3_pure -> preorder_rb_pairs_partial_solve_wit_3_aux.

Definition preorder_rb_pairs_partial_solve_wit_4_pure := 
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))))) = limit) ” 
  &&  “ (0 <= ((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ”
) \/
(
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= INT_MAX)) (PreH2 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH3 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH4 : ((Color (tree)) <= INT_MAX)) (PreH5 : ((Key (tree)) <= INT_MAX)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) >= INT_MIN)) (PreH8 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH10 : ((Color (tree)) >= INT_MIN)) (PreH11 : ((Key (tree)) >= INT_MIN)) (PreH12 : (root_pre >= INT_MIN)) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (0 <= start)) (PreH15 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : ((Zlength (old)) = limit)) (PreH18 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH19 : (Present tree )) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (0 <= (Color (tree)))) (PreH23 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
|--
  “ (0 <= ((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ” 
  &&  “ ((Zlength ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))))) = limit) ”
).

Definition preorder_rb_pairs_partial_solve_wit_4_pure_split_goal_1 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= INT_MAX)) (PreH2 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH3 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH4 : ((Color (tree)) <= INT_MAX)) (PreH5 : ((Key (tree)) <= INT_MAX)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) >= INT_MIN)) (PreH8 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH10 : ((Color (tree)) >= INT_MIN)) (PreH11 : ((Key (tree)) >= INT_MIN)) (PreH12 : (root_pre >= INT_MIN)) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (0 <= start)) (PreH15 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : ((Zlength (old)) = limit)) (PreH18 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH19 : (Present tree )) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (0 <= (Color (tree)))) (PreH23 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
|--
  “ (0 <= ((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ”
.

Definition preorder_rb_pairs_partial_solve_wit_4_pure_split_goal_2 := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) <= INT_MAX)) (PreH2 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH3 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH4 : ((Color (tree)) <= INT_MAX)) (PreH5 : ((Key (tree)) <= INT_MAX)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) >= INT_MIN)) (PreH8 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH9 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH10 : ((Color (tree)) >= INT_MIN)) (PreH11 : ((Key (tree)) >= INT_MIN)) (PreH12 : (root_pre >= INT_MIN)) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (0 <= start)) (PreH15 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH16 : (limit <= INT_MAX)) (PreH17 : ((Zlength (old)) = limit)) (PreH18 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH19 : (Present tree )) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (0 <= (Color (tree)))) (PreH23 : ((Color (tree)) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "len" ) )) # Ptr  |-> len_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
|--
  “ ((Zlength ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))))) = limit) ”
.

Definition preorder_rb_pairs_partial_solve_wit_4_aux := 
forall (len_pre: Z) (out_pre: Z) (root_pre: Z) (nodes_pre: Z) (old: (@list Z)) (limit: Z) (start: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (0 <= start)) (PreH3 : ((start + (2 * (Count (tree)) ) ) <= limit)) (PreH4 : (limit <= INT_MAX)) (PreH5 : ((Zlength (old)) = limit)) (PreH6 : ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit)) (PreH7 : (Present tree )) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (0 <= (Color (tree)))) (PreH11 : ((Color (tree)) <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength ((Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))))) = limit) ” 
  &&  “ (0 <= ((start + 2 ) + (2 * (Count ((Left (tree)))) ) )) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (0 <= start) ” 
  &&  “ ((start + (2 * (Count (tree)) ) ) <= limit) ” 
  &&  “ (limit <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = limit) ” 
  &&  “ ((((start + 2 ) + (2 * (Count ((Left (tree)))) ) ) + (2 * (Count ((Right (tree)))) ) ) <= limit) ” 
  &&  “ (Present tree ) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= (Color (tree))) ” 
  &&  “ ((Color (tree)) <= 1) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  ((len_pre) # Int  |-> ((start + 2 ) + (2 * (Count ((Left (tree)))) ) ))
  **  (IntArray.full out_pre limit (Written (old) (start) ((app ((cons ((Key (tree))) ((cons ((Color (tree))) ((@nil Z)))))) ((Preorder ((Left (tree)))))))) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
.

Definition preorder_rb_pairs_partial_solve_wit_4 := preorder_rb_pairs_partial_solve_wit_4_pure -> preorder_rb_pairs_partial_solve_wit_4_aux.

(*----- Function algoveri_llrbt_insert -----*)

Definition algoveri_llrbt_insert_safety_wit_1 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
  **  ((used_pre) # Int  |-> 0)
  **  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition algoveri_llrbt_insert_safety_wit_2 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
  **  ((used_pre) # Int  |-> 0)
  **  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_llrbt_insert_safety_wit_3 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> (-1))
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
  **  ((used_pre) # Int  |-> 0)
  **  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_safety_wit_4 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH8 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH9 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH10 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH11 : (0 <= root)) (PreH12 : (root <= INT_MAX)) (PreH13 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH14 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_safety_wit_5 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : (root < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH9 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH10 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH11 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH12 : (0 <= root)) (PreH13 : (root <= INT_MAX)) (PreH14 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH15 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ False ”
.

Definition algoveri_llrbt_insert_safety_wit_6 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH9 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH10 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH11 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH12 : (0 <= root)) (PreH13 : (root <= INT_MAX)) (PreH14 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH15 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_safety_wit_7 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH9 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH10 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH11 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH12 : (0 <= root)) (PreH13 : (root <= INT_MAX)) (PreH14 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH15 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition algoveri_llrbt_insert_safety_wit_8 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH6 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH7 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH8 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH9 : (0 <= root)) (PreH10 : (root <= INT_MAX)) (PreH11 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH12 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_safety_wit_9 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (root < 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH7 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH8 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH9 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH10 : (0 <= root)) (PreH11 : (root <= INT_MAX)) (PreH12 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH13 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ False ”
.

Definition algoveri_llrbt_insert_safety_wit_10 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH7 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH8 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH9 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH10 : (0 <= root)) (PreH11 : (root <= INT_MAX)) (PreH12 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH13 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_safety_wit_11 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH7 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH8 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH9 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH10 : (0 <= root)) (PreH11 : (root <= INT_MAX)) (PreH12 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH13 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_llrbt_insert_entail_wit_1 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
  **  ((used_pre) # Int  |-> 0)
  **  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= (Count ((Built (keys) (0))))) ” 
  &&  “ ((Count ((Built (keys) (0)))) <= 0) ” 
  &&  “ ((-1) = (Root ((Built (keys) (0))))) ”
  &&  (HeapTree nodes_pre (Built (keys) (0)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (0)))))
  **  (Pool nodes_pre (Count ((Built (keys) (0)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ ((-1) = (Root ((Built (keys) (0))))) ” 
  &&  “ ((Count ((Built (keys) (0)))) <= 0) ” 
  &&  “ (0 <= (Count ((Built (keys) (0))))) ” 
  &&  “ (0 = (Count ((Built (keys) (0))))) ”
  &&  (HeapTree nodes_pre (Built (keys) (0)) )
  **  (Pool nodes_pre (Count ((Built (keys) (0)))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_1_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ ((-1) = (Root ((Built (keys) (0))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_1_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ ((Count ((Built (keys) (0)))) <= 0) ”
.

Definition algoveri_llrbt_insert_entail_wit_1_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Built (keys) (0))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_1_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  “ (0 = (Count ((Built (keys) (0))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_1_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) ,
  (Pool nodes_pre 0 (n_pre + 1 ) )
|--
  (HeapTree nodes_pre (Built (keys) (0)) )
  **  (Pool nodes_pre (Count ((Built (keys) (0)))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_entail_wit_2 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  ((used_pre) # Int  |-> (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 )) ” 
  &&  “ (retval = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1) ” 
  &&  “ (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) ) ” 
  &&  “ (retval = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 )) ” 
  &&  “ (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ” 
  &&  “ ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) = (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (retval <= INT_MAX) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (0 <= retval) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_5 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) ) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_6 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (retval = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_7 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 )) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_8 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_9 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  “ ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) = (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_2_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))))) (PreH2 : ((Count ((Built (keys) (i)))) <= (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))))) (PreH3 : ((Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) <= ((Count ((Built (keys) (i)))) + 1 ))) (PreH4 : (i < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 1073741822)) (PreH7 : ((Zlength (keys)) = n_pre)) (PreH8 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= (Count ((Built (keys) (i)))))) (PreH12 : ((Count ((Built (keys) (i)))) <= i)) (PreH13 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Insert ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) )
  **  (Pool nodes_pre (Advance ((Built (keys) (i))) ((Znth i keys 0)) ((Count ((Built (keys) (i)))))) (n_pre + 1 ) )
|--
  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_entail_wit_3 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH9 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH10 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH11 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH12 : (0 <= root)) (PreH13 : (root <= INT_MAX)) (PreH14 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH15 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (Count ((Built (keys) ((i + 1 )))))) ” 
  &&  “ ((Count ((Built (keys) ((i + 1 ))))) <= (i + 1 )) ” 
  &&  “ (root = (Root ((Built (keys) ((i + 1 )))))) ”
  &&  (HeapTree nodes_pre (Built (keys) ((i + 1 ))) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) ((i + 1 ))))))
  **  (Pool nodes_pre (Count ((Built (keys) ((i + 1 ))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  “ (root = (Root ((Built (keys) ((i + 1 )))))) ” 
  &&  “ ((Count ((Built (keys) ((i + 1 ))))) <= (i + 1 )) ” 
  &&  “ (0 <= (Count ((Built (keys) ((i + 1 )))))) ” 
  &&  “ ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) = (Count ((Built (keys) ((i + 1 )))))) ”
  &&  (HeapTree nodes_pre (Built (keys) ((i + 1 ))) )
  **  (Pool nodes_pre (Count ((Built (keys) ((i + 1 ))))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_3_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  “ (root = (Root ((Built (keys) ((i + 1 )))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_3_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  “ ((Count ((Built (keys) ((i + 1 ))))) <= (i + 1 )) ”
.

Definition algoveri_llrbt_insert_entail_wit_3_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Built (keys) ((i + 1 )))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_3_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  “ ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) = (Count ((Built (keys) ((i + 1 )))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_3_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (i: Z) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= i)) (PreH15 : (i < n_pre)) (PreH16 : (0 <= (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH17 : ((Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= (i + 1 ))) (PreH18 : (root = (Root ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH19 : (Present (Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))) )) (PreH20 : (0 <= root)) (PreH21 : (root <= INT_MAX)) (PreH22 : (0 <= (Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))) (PreH23 : ((Color ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Built (keys) (i))) ((Znth (i) (keys) (0))) ((Count ((Built (keys) (i)))))))) (n_pre + 1 ) )
|--
  (HeapTree nodes_pre (Built (keys) ((i + 1 ))) )
  **  (Pool nodes_pre (Count ((Built (keys) ((i + 1 ))))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_entail_wit_4 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= (Count ((Build (keys))))) ” 
  &&  “ ((Count ((Build (keys)))) <= n_pre) ” 
  &&  “ (root = (Root ((Build (keys))))) ”
  &&  (HeapTree nodes_pre (Build (keys)) )
  **  ((used_pre) # Int  |-> (Count ((Build (keys)))))
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  “ (root = (Root ((Build (keys))))) ” 
  &&  “ ((Count ((Build (keys)))) <= n_pre) ” 
  &&  “ (0 <= (Count ((Build (keys))))) ” 
  &&  “ ((Count ((Built (keys) (i)))) = (Count ((Build (keys))))) ”
  &&  (HeapTree nodes_pre (Build (keys)) )
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_4_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  “ (root = (Root ((Build (keys))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_4_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  “ ((Count ((Build (keys)))) <= n_pre) ”
.

Definition algoveri_llrbt_insert_entail_wit_4_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Build (keys))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_4_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  “ ((Count ((Built (keys) (i)))) = (Count ((Build (keys))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_4_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
|--
  (HeapTree nodes_pre (Build (keys)) )
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_entail_wit_5 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  ((used_pre) # Int  |-> (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ” 
  &&  “ ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 )) ” 
  &&  “ (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ” 
  &&  “ (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ” 
  &&  “ ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1) ” 
  &&  “ (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) ) ” 
  &&  “ ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 )) ” 
  &&  “ (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ” 
  &&  “ ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) = (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ (retval <= INT_MAX) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ (0 <= retval) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_5 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) ) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_6 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 )) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_7 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_8 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  “ ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) = (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys))))))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_5_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (retval: Z) (PreH1 : (retval = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH2 : ((Count ((Build (keys)))) <= (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (PreH3 : ((Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) <= ((Count ((Build (keys)))) + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 1073741822)) (PreH6 : ((Zlength (keys)) = n_pre)) (PreH7 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH8 : (0 <= (Count ((Build (keys)))))) (PreH9 : ((Count ((Build (keys)))) <= n_pre)) (PreH10 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )
  **  (Pool nodes_pre (Advance ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) (n_pre + 1 ) )
|--
  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (retval * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_entail_wit_6 := 
(
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (root >= 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH7 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH8 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH9 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH10 : (0 <= root)) (PreH11 : (root <= INT_MAX)) (PreH12 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH13 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  ((used_pre) # Int  |-> (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (root = (Root ((Final (keys) (val_pre))))) ” 
  &&  “ (0 <= (Count ((Final (keys) (val_pre))))) ” 
  &&  “ ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 )) ” 
  &&  “ (LLRBT (Final (keys) (val_pre)) ) ” 
  &&  “ ((Color ((Final (keys) (val_pre)))) = 0) ” 
  &&  “ (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre ) ” 
  &&  “ (0 = 0) ”
  &&  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
) \/
(
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre ) ” 
  &&  “ ((Color ((Final (keys) (val_pre)))) = 0) ” 
  &&  “ (LLRBT (Final (keys) (val_pre)) ) ” 
  &&  “ ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 )) ” 
  &&  “ (0 <= (Count ((Final (keys) (val_pre))))) ” 
  &&  “ (root = (Root ((Final (keys) (val_pre))))) ” 
  &&  “ ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) = (Count ((Final (keys) (val_pre))))) ”
  &&  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
).

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_1 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre ) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_2 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ ((Color ((Final (keys) (val_pre)))) = 0) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_3 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ (LLRBT (Final (keys) (val_pre)) ) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_4 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 )) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_5 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ (0 <= (Count ((Final (keys) (val_pre))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_6 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ (root = (Root ((Final (keys) (val_pre))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_7 := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  “ ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) = (Count ((Final (keys) (val_pre))))) ”
.

Definition algoveri_llrbt_insert_entail_wit_6_split_goal_spatial := 
forall (nodes_pre: Z) (n_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH2 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= INT_MAX)) (PreH5 : ((Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH6 : ((Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) >= INT_MIN)) (PreH7 : (0 >= INT_MIN)) (PreH8 : ((Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) >= INT_MIN)) (PreH9 : (root >= 0)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 1073741822)) (PreH12 : ((Zlength (keys)) = n_pre)) (PreH13 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH14 : (0 <= (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH15 : ((Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= (n_pre + 1 ))) (PreH16 : (root = (Root ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH17 : (Present (Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))) )) (PreH18 : (0 <= root)) (PreH19 : (root <= INT_MAX)) (PreH20 : (0 <= (Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))) (PreH21 : ((Color ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) <= 1)) ,
  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> (Key ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> 0)
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root ((Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  ((&(((nodes_pre + (root * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root ((Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))))))
  **  (HeapTree nodes_pre (Left ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (HeapTree nodes_pre (Right ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) )
  **  (Pool nodes_pre (Count ((Insert ((Build (keys))) (val_pre) ((Count ((Build (keys)))))))) (n_pre + 1 ) )
|--
  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_return_wit_1 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (len: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (root = (Root ((Final (keys) (val_pre)))))) (PreH6 : (0 <= (Count ((Final (keys) (val_pre)))))) (PreH7 : ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 ))) (PreH8 : (LLRBT (Final (keys) (val_pre)) )) (PreH9 : ((Color ((Final (keys) (val_pre)))) = 0)) (PreH10 : (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre )) (PreH11 : (len = 0)) ,
  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) (Written (old) (0) ((Preorder ((Final (keys) (val_pre)))))) )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
|--
  “ ((0 + (2 * (Count ((Final (keys) (val_pre)))) ) ) = (2 * (Count ((Final (keys) (val_pre)))) )) ” 
  &&  “ (LLRBT (Final (keys) (val_pre)) ) ” 
  &&  “ ((Color ((Final (keys) (val_pre)))) = 0) ” 
  &&  “ (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre ) ”
  &&  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) (Written (old) (0) ((Preorder ((Final (keys) (val_pre)))))) )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
.

Definition algoveri_llrbt_insert_partial_solve_wit_1 := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (Count ((Built (keys) (i))))) ” 
  &&  “ ((Count ((Built (keys) (i)))) <= i) ” 
  &&  “ (root = (Root ((Built (keys) (i))))) ”
  &&  (((a_pre + (i * sizeof(INT)))) # Int  |-> (Znth i keys 0))
  **  (IntArray.missing_i a_pre i 0 n_pre keys )
  **  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
.

Definition algoveri_llrbt_insert_partial_solve_wit_2_pure := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (IntArray.full a_pre n_pre keys )
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Built (keys) (i))))) ” 
  &&  “ (0 <= (Count ((Built (keys) (i))))) ” 
  &&  “ ((Count ((Built (keys) (i)))) < (n_pre + 1 )) ” 
  &&  “ ((n_pre + 1 ) <= INT_MAX) ”
.

Definition algoveri_llrbt_insert_partial_solve_wit_2_aux := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 1073741822)) (PreH4 : ((Zlength (keys)) = n_pre)) (PreH5 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (0 <= (Count ((Built (keys) (i)))))) (PreH9 : ((Count ((Built (keys) (i)))) <= i)) (PreH10 : (root = (Root ((Built (keys) (i)))))) ,
  (IntArray.full a_pre n_pre keys )
  **  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Built (keys) (i))))) ” 
  &&  “ (0 <= (Count ((Built (keys) (i))))) ” 
  &&  “ ((Count ((Built (keys) (i)))) < (n_pre + 1 )) ” 
  &&  “ ((n_pre + 1 ) <= INT_MAX) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= (Count ((Built (keys) (i))))) ” 
  &&  “ ((Count ((Built (keys) (i)))) <= i) ” 
  &&  “ (root = (Root ((Built (keys) (i))))) ”
  &&  (HeapTree nodes_pre (Built (keys) (i)) )
  **  ((used_pre) # Int  |-> (Count ((Built (keys) (i)))))
  **  (Pool nodes_pre (Count ((Built (keys) (i)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
.

Definition algoveri_llrbt_insert_partial_solve_wit_2 := algoveri_llrbt_insert_partial_solve_wit_2_pure -> algoveri_llrbt_insert_partial_solve_wit_2_aux.

Definition algoveri_llrbt_insert_partial_solve_wit_3_pure := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (0 <= (Count ((Build (keys)))))) (PreH6 : ((Count ((Build (keys)))) <= n_pre)) (PreH7 : (root = (Root ((Build (keys)))))) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (HeapTree nodes_pre (Build (keys)) )
  **  ((used_pre) # Int  |-> (Count ((Build (keys)))))
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Build (keys))))) ” 
  &&  “ (0 <= (Count ((Build (keys))))) ” 
  &&  “ ((Count ((Build (keys)))) < (n_pre + 1 )) ” 
  &&  “ ((n_pre + 1 ) <= INT_MAX) ”
.

Definition algoveri_llrbt_insert_partial_solve_wit_3_aux := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (0 <= (Count ((Build (keys)))))) (PreH6 : ((Count ((Build (keys)))) <= n_pre)) (PreH7 : (root = (Root ((Build (keys)))))) ,
  (HeapTree nodes_pre (Build (keys)) )
  **  ((used_pre) # Int  |-> (Count ((Build (keys)))))
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Build (keys))))) ” 
  &&  “ (0 <= (Count ((Build (keys))))) ” 
  &&  “ ((Count ((Build (keys)))) < (n_pre + 1 )) ” 
  &&  “ ((n_pre + 1 ) <= INT_MAX) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= (Count ((Build (keys))))) ” 
  &&  “ ((Count ((Build (keys)))) <= n_pre) ” 
  &&  “ (root = (Root ((Build (keys))))) ”
  &&  (HeapTree nodes_pre (Build (keys)) )
  **  ((used_pre) # Int  |-> (Count ((Build (keys)))))
  **  (Pool nodes_pre (Count ((Build (keys)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
.

Definition algoveri_llrbt_insert_partial_solve_wit_3 := algoveri_llrbt_insert_partial_solve_wit_3_pure -> algoveri_llrbt_insert_partial_solve_wit_3_aux.

Definition algoveri_llrbt_insert_partial_solve_wit_4_pure := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (len: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (root = (Root ((Final (keys) (val_pre)))))) (PreH6 : (0 <= (Count ((Final (keys) (val_pre)))))) (PreH7 : ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 ))) (PreH8 : (LLRBT (Final (keys) (val_pre)) )) (PreH9 : ((Color ((Final (keys) (val_pre)))) = 0)) (PreH10 : (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre )) (PreH11 : (len = 0)) ,
  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Final (keys) (val_pre))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (2 * (Count ((Final (keys) (val_pre)))) ) ) <= (2 * (n_pre + 1 ) )) ” 
  &&  “ ((2 * (n_pre + 1 ) ) <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ”
.

Definition algoveri_llrbt_insert_partial_solve_wit_4_aux := 
forall (used_pre: Z) (nodes_pre: Z) (out_pre: Z) (n_pre: Z) (a_pre: Z) (val_pre: Z) (old: (@list Z)) (keys: (@list Z)) (root: Z) (len: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 1073741822)) (PreH3 : ((Zlength (keys)) = n_pre)) (PreH4 : ((Zlength (old)) = (2 * (n_pre + 1 ) ))) (PreH5 : (root = (Root ((Final (keys) (val_pre)))))) (PreH6 : (0 <= (Count ((Final (keys) (val_pre)))))) (PreH7 : ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 ))) (PreH8 : (LLRBT (Final (keys) (val_pre)) )) (PreH9 : ((Color ((Final (keys) (val_pre)))) = 0)) (PreH10 : (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre )) (PreH11 : (len = 0)) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
|--
  “ (root = (Root ((Final (keys) (val_pre))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (2 * (Count ((Final (keys) (val_pre)))) ) ) <= (2 * (n_pre + 1 ) )) ” 
  &&  “ ((2 * (n_pre + 1 ) ) <= INT_MAX) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 1073741822) ” 
  &&  “ ((Zlength (keys)) = n_pre) ” 
  &&  “ ((Zlength (old)) = (2 * (n_pre + 1 ) )) ” 
  &&  “ (root = (Root ((Final (keys) (val_pre))))) ” 
  &&  “ (0 <= (Count ((Final (keys) (val_pre))))) ” 
  &&  “ ((Count ((Final (keys) (val_pre)))) <= (n_pre + 1 )) ” 
  &&  “ (LLRBT (Final (keys) (val_pre)) ) ” 
  &&  “ ((Color ((Final (keys) (val_pre)))) = 0) ” 
  &&  “ (InsertResult (Build (keys)) (Final (keys) (val_pre)) val_pre ) ” 
  &&  “ (len = 0) ”
  &&  (HeapTree nodes_pre (Final (keys) (val_pre)) )
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  (IntArray.full out_pre (2 * (n_pre + 1 ) ) old )
  **  ((used_pre) # Int  |-> (Count ((Final (keys) (val_pre)))))
  **  (Pool nodes_pre (Count ((Final (keys) (val_pre)))) (n_pre + 1 ) )
  **  (IntArray.full a_pre n_pre keys )
.

Definition algoveri_llrbt_insert_partial_solve_wit_4 := algoveri_llrbt_insert_partial_solve_wit_4_pure -> algoveri_llrbt_insert_partial_solve_wit_4_aux.

Module Type VC_Correct.


Axiom proof_of_new_rb_node_safety_wit_1 : new_rb_node_safety_wit_1.
Axiom proof_of_new_rb_node_safety_wit_2 : new_rb_node_safety_wit_2.
Axiom proof_of_new_rb_node_safety_wit_3 : new_rb_node_safety_wit_3.
Axiom proof_of_new_rb_node_safety_wit_4 : new_rb_node_safety_wit_4.
Axiom proof_of_new_rb_node_safety_wit_5 : new_rb_node_safety_wit_5.
Axiom proof_of_new_rb_node_safety_wit_6 : new_rb_node_safety_wit_6.
Axiom proof_of_new_rb_node_entail_wit_1 : new_rb_node_entail_wit_1.
Axiom proof_of_new_rb_node_return_wit_1 : new_rb_node_return_wit_1.
Axiom proof_of_is_red_safety_wit_1 : is_red_safety_wit_1.
Axiom proof_of_is_red_safety_wit_2 : is_red_safety_wit_2.
Axiom proof_of_is_red_safety_wit_3 : is_red_safety_wit_3.
Axiom proof_of_is_red_entail_wit_1 : is_red_entail_wit_1.
Axiom proof_of_is_red_return_wit_1 : is_red_return_wit_1.
Axiom proof_of_is_red_return_wit_2 : is_red_return_wit_2.
Axiom proof_of_is_red_return_wit_3 : is_red_return_wit_3.
Axiom proof_of_left_of_safety_wit_1 : left_of_safety_wit_1.
Axiom proof_of_left_of_safety_wit_2 : left_of_safety_wit_2.
Axiom proof_of_left_of_entail_wit_1 : left_of_entail_wit_1.
Axiom proof_of_left_of_return_wit_1 : left_of_return_wit_1.
Axiom proof_of_rotate_left_rb_safety_wit_1 : rotate_left_rb_safety_wit_1.
Axiom proof_of_rotate_left_rb_safety_wit_2 : rotate_left_rb_safety_wit_2.
Axiom proof_of_rotate_left_rb_safety_wit_3 : rotate_left_rb_safety_wit_3.
Axiom proof_of_rotate_left_rb_entail_wit_1 : rotate_left_rb_entail_wit_1.
Axiom proof_of_rotate_left_rb_entail_wit_2 : rotate_left_rb_entail_wit_2.
Axiom proof_of_rotate_left_rb_return_wit_1 : rotate_left_rb_return_wit_1.
Axiom proof_of_rotate_left_rb_return_wit_2 : rotate_left_rb_return_wit_2.
Axiom proof_of_rotate_left_rb_return_wit_3 : rotate_left_rb_return_wit_3.
Axiom proof_of_rotate_right_rb_safety_wit_1 : rotate_right_rb_safety_wit_1.
Axiom proof_of_rotate_right_rb_safety_wit_2 : rotate_right_rb_safety_wit_2.
Axiom proof_of_rotate_right_rb_safety_wit_3 : rotate_right_rb_safety_wit_3.
Axiom proof_of_rotate_right_rb_entail_wit_1 : rotate_right_rb_entail_wit_1.
Axiom proof_of_rotate_right_rb_entail_wit_2 : rotate_right_rb_entail_wit_2.
Axiom proof_of_rotate_right_rb_return_wit_1 : rotate_right_rb_return_wit_1.
Axiom proof_of_rotate_right_rb_return_wit_2 : rotate_right_rb_return_wit_2.
Axiom proof_of_rotate_right_rb_return_wit_3 : rotate_right_rb_return_wit_3.
Axiom proof_of_flip_colors_rb_safety_wit_1 : flip_colors_rb_safety_wit_1.
Axiom proof_of_flip_colors_rb_safety_wit_2 : flip_colors_rb_safety_wit_2.
Axiom proof_of_flip_colors_rb_safety_wit_3 : flip_colors_rb_safety_wit_3.
Axiom proof_of_flip_colors_rb_safety_wit_4 : flip_colors_rb_safety_wit_4.
Axiom proof_of_flip_colors_rb_safety_wit_5 : flip_colors_rb_safety_wit_5.
Axiom proof_of_flip_colors_rb_safety_wit_6 : flip_colors_rb_safety_wit_6.
Axiom proof_of_flip_colors_rb_safety_wit_7 : flip_colors_rb_safety_wit_7.
Axiom proof_of_flip_colors_rb_safety_wit_8 : flip_colors_rb_safety_wit_8.
Axiom proof_of_flip_colors_rb_safety_wit_9 : flip_colors_rb_safety_wit_9.
Axiom proof_of_flip_colors_rb_entail_wit_1 : flip_colors_rb_entail_wit_1.
Axiom proof_of_flip_colors_rb_entail_wit_2 : flip_colors_rb_entail_wit_2.
Axiom proof_of_flip_colors_rb_return_wit_1 : flip_colors_rb_return_wit_1.
Axiom proof_of_flip_colors_rb_return_wit_2 : flip_colors_rb_return_wit_2.
Axiom proof_of_flip_colors_rb_return_wit_3 : flip_colors_rb_return_wit_3.
Axiom proof_of_flip_colors_rb_return_wit_4 : flip_colors_rb_return_wit_4.
Axiom proof_of_fixup_rb_safety_wit_1 : fixup_rb_safety_wit_1.
Axiom proof_of_fixup_rb_entail_wit_1 : fixup_rb_entail_wit_1.
Axiom proof_of_fixup_rb_entail_wit_2 : fixup_rb_entail_wit_2.
Axiom proof_of_fixup_rb_entail_wit_3_1 : fixup_rb_entail_wit_3_1.
Axiom proof_of_fixup_rb_entail_wit_3_2 : fixup_rb_entail_wit_3_2.
Axiom proof_of_fixup_rb_entail_wit_3_3 : fixup_rb_entail_wit_3_3.
Axiom proof_of_fixup_rb_entail_wit_4 : fixup_rb_entail_wit_4.
Axiom proof_of_fixup_rb_entail_wit_5_1 : fixup_rb_entail_wit_5_1.
Axiom proof_of_fixup_rb_entail_wit_5_2 : fixup_rb_entail_wit_5_2.
Axiom proof_of_fixup_rb_entail_wit_5_3 : fixup_rb_entail_wit_5_3.
Axiom proof_of_fixup_rb_entail_wit_6 : fixup_rb_entail_wit_6.
Axiom proof_of_fixup_rb_return_wit_1 : fixup_rb_return_wit_1.
Axiom proof_of_fixup_rb_return_wit_2 : fixup_rb_return_wit_2.
Axiom proof_of_fixup_rb_return_wit_3 : fixup_rb_return_wit_3.
Axiom proof_of_fixup_rb_return_wit_4 : fixup_rb_return_wit_4.
Axiom proof_of_fixup_rb_partial_solve_wit_1_pure : fixup_rb_partial_solve_wit_1_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_1 : fixup_rb_partial_solve_wit_1.
Axiom proof_of_fixup_rb_partial_solve_wit_2_pure : fixup_rb_partial_solve_wit_2_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_2 : fixup_rb_partial_solve_wit_2.
Axiom proof_of_fixup_rb_partial_solve_wit_3_pure : fixup_rb_partial_solve_wit_3_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_3 : fixup_rb_partial_solve_wit_3.
Axiom proof_of_fixup_rb_partial_solve_wit_4_pure : fixup_rb_partial_solve_wit_4_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_4 : fixup_rb_partial_solve_wit_4.
Axiom proof_of_fixup_rb_partial_solve_wit_5_pure : fixup_rb_partial_solve_wit_5_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_5 : fixup_rb_partial_solve_wit_5.
Axiom proof_of_fixup_rb_partial_solve_wit_6_pure : fixup_rb_partial_solve_wit_6_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_6 : fixup_rb_partial_solve_wit_6.
Axiom proof_of_fixup_rb_partial_solve_wit_7_pure : fixup_rb_partial_solve_wit_7_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_7 : fixup_rb_partial_solve_wit_7.
Axiom proof_of_fixup_rb_partial_solve_wit_8_pure : fixup_rb_partial_solve_wit_8_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_8 : fixup_rb_partial_solve_wit_8.
Axiom proof_of_fixup_rb_partial_solve_wit_9_pure : fixup_rb_partial_solve_wit_9_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_9 : fixup_rb_partial_solve_wit_9.
Axiom proof_of_fixup_rb_partial_solve_wit_10_pure : fixup_rb_partial_solve_wit_10_pure.
Axiom proof_of_fixup_rb_partial_solve_wit_10 : fixup_rb_partial_solve_wit_10.
Axiom proof_of_llrbt_insert_node_safety_wit_1 : llrbt_insert_node_safety_wit_1.
Axiom proof_of_llrbt_insert_node_safety_wit_2 : llrbt_insert_node_safety_wit_2.
Axiom proof_of_llrbt_insert_node_entail_wit_1 : llrbt_insert_node_entail_wit_1.
Axiom proof_of_llrbt_insert_node_entail_wit_2_1 : llrbt_insert_node_entail_wit_2_1.
Axiom proof_of_llrbt_insert_node_entail_wit_2_2 : llrbt_insert_node_entail_wit_2_2.
Axiom proof_of_llrbt_insert_node_entail_wit_2_3 : llrbt_insert_node_entail_wit_2_3.
Axiom proof_of_llrbt_insert_node_return_wit_1 : llrbt_insert_node_return_wit_1.
Axiom proof_of_llrbt_insert_node_return_wit_2 : llrbt_insert_node_return_wit_2.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_1_pure : llrbt_insert_node_partial_solve_wit_1_pure.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_1 : llrbt_insert_node_partial_solve_wit_1.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_2_pure : llrbt_insert_node_partial_solve_wit_2_pure.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_2 : llrbt_insert_node_partial_solve_wit_2.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_3_pure : llrbt_insert_node_partial_solve_wit_3_pure.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_3 : llrbt_insert_node_partial_solve_wit_3.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_4_pure : llrbt_insert_node_partial_solve_wit_4_pure.
Axiom proof_of_llrbt_insert_node_partial_solve_wit_4 : llrbt_insert_node_partial_solve_wit_4.
Axiom proof_of_preorder_rb_pairs_safety_wit_1 : preorder_rb_pairs_safety_wit_1.
Axiom proof_of_preorder_rb_pairs_safety_wit_2 : preorder_rb_pairs_safety_wit_2.
Axiom proof_of_preorder_rb_pairs_safety_wit_3 : preorder_rb_pairs_safety_wit_3.
Axiom proof_of_preorder_rb_pairs_safety_wit_4 : preorder_rb_pairs_safety_wit_4.
Axiom proof_of_preorder_rb_pairs_safety_wit_5 : preorder_rb_pairs_safety_wit_5.
Axiom proof_of_preorder_rb_pairs_entail_wit_1 : preorder_rb_pairs_entail_wit_1.
Axiom proof_of_preorder_rb_pairs_entail_wit_2 : preorder_rb_pairs_entail_wit_2.
Axiom proof_of_preorder_rb_pairs_entail_wit_3 : preorder_rb_pairs_entail_wit_3.
Axiom proof_of_preorder_rb_pairs_entail_wit_4 : preorder_rb_pairs_entail_wit_4.
Axiom proof_of_preorder_rb_pairs_return_wit_1 : preorder_rb_pairs_return_wit_1.
Axiom proof_of_preorder_rb_pairs_return_wit_2 : preorder_rb_pairs_return_wit_2.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_1 : preorder_rb_pairs_partial_solve_wit_1.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_2 : preorder_rb_pairs_partial_solve_wit_2.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_3_pure : preorder_rb_pairs_partial_solve_wit_3_pure.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_3 : preorder_rb_pairs_partial_solve_wit_3.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_4_pure : preorder_rb_pairs_partial_solve_wit_4_pure.
Axiom proof_of_preorder_rb_pairs_partial_solve_wit_4 : preorder_rb_pairs_partial_solve_wit_4.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_1 : algoveri_llrbt_insert_safety_wit_1.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_2 : algoveri_llrbt_insert_safety_wit_2.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_3 : algoveri_llrbt_insert_safety_wit_3.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_4 : algoveri_llrbt_insert_safety_wit_4.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_5 : algoveri_llrbt_insert_safety_wit_5.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_6 : algoveri_llrbt_insert_safety_wit_6.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_7 : algoveri_llrbt_insert_safety_wit_7.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_8 : algoveri_llrbt_insert_safety_wit_8.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_9 : algoveri_llrbt_insert_safety_wit_9.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_10 : algoveri_llrbt_insert_safety_wit_10.
Axiom proof_of_algoveri_llrbt_insert_safety_wit_11 : algoveri_llrbt_insert_safety_wit_11.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_1 : algoveri_llrbt_insert_entail_wit_1.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_2 : algoveri_llrbt_insert_entail_wit_2.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_3 : algoveri_llrbt_insert_entail_wit_3.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_4 : algoveri_llrbt_insert_entail_wit_4.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_5 : algoveri_llrbt_insert_entail_wit_5.
Axiom proof_of_algoveri_llrbt_insert_entail_wit_6 : algoveri_llrbt_insert_entail_wit_6.
Axiom proof_of_algoveri_llrbt_insert_return_wit_1 : algoveri_llrbt_insert_return_wit_1.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_1 : algoveri_llrbt_insert_partial_solve_wit_1.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_2_pure : algoveri_llrbt_insert_partial_solve_wit_2_pure.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_2 : algoveri_llrbt_insert_partial_solve_wit_2.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_3_pure : algoveri_llrbt_insert_partial_solve_wit_3_pure.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_3 : algoveri_llrbt_insert_partial_solve_wit_3.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_4_pure : algoveri_llrbt_insert_partial_solve_wit_4_pure.
Axiom proof_of_algoveri_llrbt_insert_partial_solve_wit_4 : algoveri_llrbt_insert_partial_solve_wit_4.

End VC_Correct.
