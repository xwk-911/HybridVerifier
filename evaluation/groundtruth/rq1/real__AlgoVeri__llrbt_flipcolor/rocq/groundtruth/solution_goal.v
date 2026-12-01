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
Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_flipcolor.rocq.spec_lib.
Local Open Scope sac.

(*----- Function algoveri_llrbt_flipcolor -----*)

Definition algoveri_llrbt_flipcolor_safety_wit_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ ((1 - col ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - col )) ”
.

Definition algoveri_llrbt_flipcolor_safety_wit_2 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_llrbt_flipcolor_safety_wit_3 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ ((1 - (1 - col ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (1 - col ) )) ”
.

Definition algoveri_llrbt_flipcolor_safety_wit_4 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_llrbt_flipcolor_safety_wit_5 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ ((1 - (1 - col ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 - (1 - col ) )) ”
.

Definition algoveri_llrbt_flipcolor_safety_wit_6 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((( &( "right" ) )) # Int  |-> right_index)
  **  ((( &( "left" ) )) # Int  |-> left_index)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= left_index) ” 
  &&  “ (left_index <= INT_MAX) ” 
  &&  “ (0 <= right_index) ” 
  &&  “ (right_index <= INT_MAX) ” 
  &&  “ (0 <= col) ” 
  &&  “ (col <= 1) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (right_index <= INT_MAX) ” 
  &&  “ (0 <= right_index) ” 
  &&  “ (left_index <= INT_MAX) ” 
  &&  “ (0 <= left_index) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
).

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (right_index <= INT_MAX) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_2 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (0 <= right_index) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_3 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (left_index <= INT_MAX) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_4 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (0 <= left_index) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_5 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_6 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  “ (0 <= root_pre) ”
.

Definition algoveri_llrbt_flipcolor_entail_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= col)) (PreH2 : (col <= 1)) ,
  (HeapTree nodes_pre (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> col)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
.

Definition algoveri_llrbt_flipcolor_return_wit_1 := 
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : (0 <= root_pre)) (PreH2 : (root_pre <= INT_MAX)) (PreH3 : (0 <= left_index)) (PreH4 : (left_index <= INT_MAX)) (PreH5 : (0 <= right_index)) (PreH6 : (right_index <= INT_MAX)) (PreH7 : (0 <= col)) (PreH8 : (col <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (root_pre = root_pre) ” 
  &&  “ (FlipResult (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) ) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) )
) \/
(
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : ((Root (c)) <= INT_MAX)) (PreH3 : (uv <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : ((1 - (1 - col ) ) <= INT_MAX)) (PreH7 : (lv <= INT_MAX)) (PreH8 : (right_index <= INT_MAX)) (PreH9 : (left_index <= INT_MAX)) (PreH10 : ((1 - col ) <= INT_MAX)) (PreH11 : (rv <= INT_MAX)) (PreH12 : ((Root (d)) >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : (uv >= INT_MIN)) (PreH15 : ((Root (b)) >= INT_MIN)) (PreH16 : ((Root (a)) >= INT_MIN)) (PreH17 : ((1 - (1 - col ) ) >= INT_MIN)) (PreH18 : (lv >= INT_MIN)) (PreH19 : (right_index >= INT_MIN)) (PreH20 : (left_index >= INT_MIN)) (PreH21 : ((1 - col ) >= INT_MIN)) (PreH22 : (rv >= INT_MIN)) (PreH23 : (0 <= root_pre)) (PreH24 : (root_pre <= INT_MAX)) (PreH25 : (0 <= left_index)) (PreH26 : (left_index <= INT_MAX)) (PreH27 : (0 <= right_index)) (PreH28 : (right_index <= INT_MAX)) (PreH29 : (0 <= col)) (PreH30 : (col <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (FlipResult (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) ) ”
  &&  (HeapTree nodes_pre (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) )
).

Definition algoveri_llrbt_flipcolor_return_wit_1_split_goal_1 := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : ((Root (c)) <= INT_MAX)) (PreH3 : (uv <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : ((1 - (1 - col ) ) <= INT_MAX)) (PreH7 : (lv <= INT_MAX)) (PreH8 : (right_index <= INT_MAX)) (PreH9 : (left_index <= INT_MAX)) (PreH10 : ((1 - col ) <= INT_MAX)) (PreH11 : (rv <= INT_MAX)) (PreH12 : ((Root (d)) >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : (uv >= INT_MIN)) (PreH15 : ((Root (b)) >= INT_MIN)) (PreH16 : ((Root (a)) >= INT_MIN)) (PreH17 : ((1 - (1 - col ) ) >= INT_MIN)) (PreH18 : (lv >= INT_MIN)) (PreH19 : (right_index >= INT_MIN)) (PreH20 : (left_index >= INT_MIN)) (PreH21 : ((1 - col ) >= INT_MIN)) (PreH22 : (rv >= INT_MIN)) (PreH23 : (0 <= root_pre)) (PreH24 : (root_pre <= INT_MAX)) (PreH25 : (0 <= left_index)) (PreH26 : (left_index <= INT_MAX)) (PreH27 : (0 <= right_index)) (PreH28 : (right_index <= INT_MAX)) (PreH29 : (0 <= col)) (PreH30 : (col <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  “ (FlipResult (Node (root_pre) (rv) (col) ((Node (left_index) (lv) ((1 - col )) (a) (b))) ((Node (right_index) (uv) ((1 - col )) (c) (d)))) (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) ) ”
.

Definition algoveri_llrbt_flipcolor_return_wit_1_split_goal_spatial := 
forall (root_pre: Z) (nodes_pre: Z) (d: Tree) (c: Tree) (b: Tree) (a: Tree) (col: Z) (uv: Z) (lv: Z) (rv: Z) (right_index: Z) (left_index: Z) (PreH1 : ((Root (d)) <= INT_MAX)) (PreH2 : ((Root (c)) <= INT_MAX)) (PreH3 : (uv <= INT_MAX)) (PreH4 : ((Root (b)) <= INT_MAX)) (PreH5 : ((Root (a)) <= INT_MAX)) (PreH6 : ((1 - (1 - col ) ) <= INT_MAX)) (PreH7 : (lv <= INT_MAX)) (PreH8 : (right_index <= INT_MAX)) (PreH9 : (left_index <= INT_MAX)) (PreH10 : ((1 - col ) <= INT_MAX)) (PreH11 : (rv <= INT_MAX)) (PreH12 : ((Root (d)) >= INT_MIN)) (PreH13 : ((Root (c)) >= INT_MIN)) (PreH14 : (uv >= INT_MIN)) (PreH15 : ((Root (b)) >= INT_MIN)) (PreH16 : ((Root (a)) >= INT_MIN)) (PreH17 : ((1 - (1 - col ) ) >= INT_MIN)) (PreH18 : (lv >= INT_MIN)) (PreH19 : (right_index >= INT_MIN)) (PreH20 : (left_index >= INT_MIN)) (PreH21 : ((1 - col ) >= INT_MIN)) (PreH22 : (rv >= INT_MIN)) (PreH23 : (0 <= root_pre)) (PreH24 : (root_pre <= INT_MAX)) (PreH25 : (0 <= left_index)) (PreH26 : (left_index <= INT_MAX)) (PreH27 : (0 <= right_index)) (PreH28 : (right_index <= INT_MAX)) (PreH29 : (0 <= col)) (PreH30 : (col <= 1)) ,
  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> rv)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - col ))
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> left_index)
  **  ((&(((nodes_pre + (root_pre * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> right_index)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> lv)
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (a)))
  **  ((&(((nodes_pre + (left_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (b)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "val")) # Int  |-> uv)
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "red")) # Int  |-> (1 - (1 - col ) ))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "left")) # Int  |-> (Root (c)))
  **  ((&(((nodes_pre + (right_index * sizeof( "RBNode" ))))  # "RBNode" ->ₛ "right")) # Int  |-> (Root (d)))
  **  (HeapTree nodes_pre a )
  **  (HeapTree nodes_pre b )
  **  (HeapTree nodes_pre c )
  **  (HeapTree nodes_pre d )
|--
  (HeapTree nodes_pre (Node (root_pre) (rv) ((1 - col )) ((Node (left_index) (lv) (col) (a) (b))) ((Node (right_index) (uv) (col) (c) (d)))) )
.

Module Type VC_Correct.


Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_1 : algoveri_llrbt_flipcolor_safety_wit_1.
Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_2 : algoveri_llrbt_flipcolor_safety_wit_2.
Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_3 : algoveri_llrbt_flipcolor_safety_wit_3.
Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_4 : algoveri_llrbt_flipcolor_safety_wit_4.
Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_5 : algoveri_llrbt_flipcolor_safety_wit_5.
Axiom proof_of_algoveri_llrbt_flipcolor_safety_wit_6 : algoveri_llrbt_flipcolor_safety_wit_6.
Axiom proof_of_algoveri_llrbt_flipcolor_entail_wit_1 : algoveri_llrbt_flipcolor_entail_wit_1.
Axiom proof_of_algoveri_llrbt_flipcolor_return_wit_1 : algoveri_llrbt_flipcolor_return_wit_1.

End VC_Correct.
