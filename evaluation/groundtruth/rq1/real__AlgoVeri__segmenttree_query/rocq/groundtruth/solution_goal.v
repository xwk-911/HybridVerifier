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
Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib.
Local Open Scope sac.

(*----- Function imax -----*)

Definition imax_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre <= b_pre)) ,
  TT && emp 
|--
  “ (b_pre = (Zmax (a_pre) (b_pre))) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre <= b_pre)) ,
  TT && emp 
|--
  “ (b_pre = (Zmax (a_pre) (b_pre))) ”
  &&  emp
).

Definition imax_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre <= b_pre)) ,
  (b_pre = (Zmax (a_pre) (b_pre)))
.

Definition imax_return_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre > b_pre)) ,
  TT && emp 
|--
  “ (a_pre = (Zmax (a_pre) (b_pre))) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre > b_pre)) ,
  TT && emp 
|--
  “ (a_pre = (Zmax (a_pre) (b_pre))) ”
  &&  emp
).

Definition imax_return_wit_2_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (a_pre > b_pre)) ,
  (a_pre = (Zmax (a_pre) (b_pre)))
.

(*----- Function new_segment_node -----*)

Definition new_segment_node_safety_wit_1 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ ((start + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition new_segment_node_safety_wit_2 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_segment_node_safety_wit_3 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition new_segment_node_safety_wit_4 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_segment_node_safety_wit_5 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition new_segment_node_safety_wit_6 := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "val" ) )) # Int  |-> val_pre)
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition new_segment_node_entail_wit_1 := 
(
forall (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |->_)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |->_)
) \/
(
forall (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  (Pool nodes_pre start cap )
|--
  EX (x_5: Z)  (x_4: Z)  (x_3: Z)  (x_2: Z)  (x: Z) ,
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> x_5)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> x_4)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> x_3)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> x_2)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> x)
  **  (Pool nodes_pre (start + 1 ) cap )
).

Definition new_segment_node_return_wit_1 := 
(
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (used_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : (0 <= start)) (PreH2 : (start < cap)) (PreH3 : (cap <= INT_MAX)) ,
  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (start = start) ”
  &&  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre val_pre (-1) (-1) )
) \/
(
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (val_pre <= INT_MAX)) (PreH3 : (high_pre <= INT_MAX)) (PreH4 : (low_pre <= INT_MAX)) (PreH5 : ((-1) >= INT_MIN)) (PreH6 : (val_pre >= INT_MIN)) (PreH7 : (high_pre >= INT_MIN)) (PreH8 : (low_pre >= INT_MIN)) (PreH9 : (0 <= start)) (PreH10 : (start < cap)) (PreH11 : (cap <= INT_MAX)) ,
  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre val_pre (-1) (-1) )
).

Definition new_segment_node_return_wit_1_split_goal_spatial := 
forall (val_pre: Z) (high_pre: Z) (low_pre: Z) (nodes_pre: Z) (cap: Z) (start: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (val_pre <= INT_MAX)) (PreH3 : (high_pre <= INT_MAX)) (PreH4 : (low_pre <= INT_MAX)) (PreH5 : ((-1) >= INT_MIN)) (PreH6 : (val_pre >= INT_MIN)) (PreH7 : (high_pre >= INT_MIN)) (PreH8 : (low_pre >= INT_MIN)) (PreH9 : (0 <= start)) (PreH10 : (start < cap)) (PreH11 : (cap <= INT_MAX)) ,
  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> val_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre val_pre (-1) (-1) )
.

(*----- Function algoveri_segmenttree_build_from_array -----*)

Definition algoveri_segmenttree_build_from_array_safety_wit_1 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (Nonneg aa low_pre high_pre )) (PreH6 : (0 <= start)) (PreH7 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH8 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ ((low_pre + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (low_pre + 1 )) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_2 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (Nonneg aa low_pre high_pre )) (PreH6 : (0 <= start)) (PreH7 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH8 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_3 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) <> high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_4 := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
) \/
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
).

Definition algoveri_segmenttree_build_from_array_safety_wit_4_split_goal_1 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_4_split_goal_2 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((INT_MIN) <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_5 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (((high_pre - low_pre ) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_6 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((high_pre - low_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (high_pre - low_pre )) ”
.

Definition algoveri_segmenttree_build_from_array_safety_wit_7 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition algoveri_segmenttree_build_from_array_entail_wit_1 := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (retval: Z) (PreH1 : (retval = start)) (PreH2 : ((low_pre + 1 ) <> high_pre)) (PreH3 : (0 <= low_pre)) (PreH4 : (low_pre < high_pre)) (PreH5 : (high_pre <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (Nonneg aa low_pre high_pre )) (PreH8 : (0 <= start)) (PreH9 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH10 : (cap <= INT_MAX)) ,
  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre 0 (-1) (-1) )
  **  ((( &( "id" ) )) # Int  |-> retval)
  **  (IntArray.full a_pre n aa )
|--
  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((( &( "id" ) )) # Int  |-> start)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
) \/
(
forall (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (retval: Z) (PreH1 : (retval = start)) (PreH2 : ((low_pre + 1 ) <> high_pre)) (PreH3 : (0 <= low_pre)) (PreH4 : (low_pre < high_pre)) (PreH5 : (high_pre <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (Nonneg aa low_pre high_pre )) (PreH8 : (0 <= start)) (PreH9 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH10 : (cap <= INT_MAX)) ,
  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre 0 (-1) (-1) )
|--
  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
).

Definition algoveri_segmenttree_build_from_array_entail_wit_1_split_goal_spatial := 
forall (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (retval: Z) (PreH1 : (retval = start)) (PreH2 : ((low_pre + 1 ) <> high_pre)) (PreH3 : (0 <= low_pre)) (PreH4 : (low_pre < high_pre)) (PreH5 : (high_pre <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (Nonneg aa low_pre high_pre )) (PreH8 : (0 <= start)) (PreH9 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH10 : (cap <= INT_MAX)) ,
  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre 0 (-1) (-1) )
|--
  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
.

Definition algoveri_segmenttree_build_from_array_return_wit_1 := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree_2: Tree) (retval: Z) (tree_3: Tree) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = (Zmax ((Value (tree_2))) ((Value (tree_3)))))) (PreH2 : (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH3 : ((Root (tree_3)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH4 : (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_3 )) (PreH5 : (retval = (start + 1 ))) (PreH6 : ((Root (tree_2)) = (start + 1 ))) (PreH7 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree_2 )) (PreH8 : (0 <= low_pre)) (PreH9 : (low_pre < high_pre)) (PreH10 : (high_pre <= n)) (PreH11 : (n <= INT_MAX)) (PreH12 : ((low_pre + 1 ) <> high_pre)) (PreH13 : (Nonneg aa low_pre high_pre )) (PreH14 : (0 <= start)) (PreH15 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH16 : (cap <= INT_MAX)) ,
  ((&(((nodes_pre + (retval_2 * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_3)))
  **  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_3)))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_3)))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_3)))))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_3)))))
  **  (HeapTree nodes_pre (Left (tree_3)) )
  **  (HeapTree nodes_pre (Right (tree_3)) )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> retval_3)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
|--
  EX (tree: Tree) ,
  “ (start = start) ” 
  &&  “ ((Root (tree)) = start) ” 
  &&  “ (ArrayTree aa low_pre high_pre tree ) ”
  &&  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> ((start + (2 * (high_pre - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre ((start + (2 * (high_pre - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree_2: Tree) (retval: Z) (tree_3: Tree) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_2 <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (retval_3 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : ((Root ((Right (tree_2)))) <= INT_MAX)) (PreH7 : ((Root ((Left (tree_2)))) <= INT_MAX)) (PreH8 : ((High (tree_2)) <= INT_MAX)) (PreH9 : ((Low (tree_2)) <= INT_MAX)) (PreH10 : ((Root ((Right (tree_3)))) <= INT_MAX)) (PreH11 : ((Root ((Left (tree_3)))) <= INT_MAX)) (PreH12 : ((High (tree_3)) <= INT_MAX)) (PreH13 : ((Low (tree_3)) <= INT_MAX)) (PreH14 : ((Value (tree_2)) <= INT_MAX)) (PreH15 : ((Value (tree_3)) <= INT_MAX)) (PreH16 : (retval_2 >= INT_MIN)) (PreH17 : (retval >= INT_MIN)) (PreH18 : (retval_3 >= INT_MIN)) (PreH19 : (high_pre >= INT_MIN)) (PreH20 : (low_pre >= INT_MIN)) (PreH21 : ((Root ((Right (tree_2)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree_2)))) >= INT_MIN)) (PreH23 : ((High (tree_2)) >= INT_MIN)) (PreH24 : ((Low (tree_2)) >= INT_MIN)) (PreH25 : ((Root ((Right (tree_3)))) >= INT_MIN)) (PreH26 : ((Root ((Left (tree_3)))) >= INT_MIN)) (PreH27 : ((High (tree_3)) >= INT_MIN)) (PreH28 : ((Low (tree_3)) >= INT_MIN)) (PreH29 : ((Value (tree_2)) >= INT_MIN)) (PreH30 : ((Value (tree_3)) >= INT_MIN)) (PreH31 : (retval_3 = (Zmax ((Value (tree_2))) ((Value (tree_3)))))) (PreH32 : (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH33 : ((Root (tree_3)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH34 : (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_3 )) (PreH35 : (retval = (start + 1 ))) (PreH36 : ((Root (tree_2)) = (start + 1 ))) (PreH37 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree_2 )) (PreH38 : (0 <= low_pre)) (PreH39 : (low_pre < high_pre)) (PreH40 : (high_pre <= n)) (PreH41 : (n <= INT_MAX)) (PreH42 : ((low_pre + 1 ) <> high_pre)) (PreH43 : (Nonneg aa low_pre high_pre )) (PreH44 : (0 <= start)) (PreH45 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH46 : (cap <= INT_MAX)) ,
  ((&(((nodes_pre + (retval_2 * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_3)))
  **  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_3)))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_3)))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_3)))))
  **  ((&(((nodes_pre + ((Root (tree_3)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_3)))))
  **  (HeapTree nodes_pre (Left (tree_3)) )
  **  (HeapTree nodes_pre (Right (tree_3)) )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> retval_3)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
|--
  EX (tree: Tree) ,
  “ ((((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) = ((start + (2 * (high_pre - low_pre ) ) ) - 1 )) ” 
  &&  “ ((Root (tree)) = start) ” 
  &&  “ (ArrayTree aa low_pre high_pre tree ) ”
  &&  (Pool nodes_pre ((start + (2 * (high_pre - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition algoveri_segmenttree_build_from_array_return_wit_2 := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (retval: Z) (PreH1 : (retval = start)) (PreH2 : ((low_pre + 1 ) = high_pre)) (PreH3 : (0 <= low_pre)) (PreH4 : (low_pre < high_pre)) (PreH5 : (high_pre <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (Nonneg aa low_pre high_pre )) (PreH8 : (0 <= start)) (PreH9 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH10 : (cap <= INT_MAX)) ,
  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre (Znth low_pre aa 0) (-1) (-1) )
  **  (IntArray.full a_pre n aa )
|--
  EX (tree: Tree) ,
  “ (retval = start) ” 
  &&  “ ((Root (tree)) = start) ” 
  &&  “ (ArrayTree aa low_pre high_pre tree ) ”
  &&  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> ((start + (2 * (high_pre - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre ((start + (2 * (high_pre - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (retval: Z) (PreH1 : (retval = start)) (PreH2 : ((low_pre + 1 ) = high_pre)) (PreH3 : (0 <= low_pre)) (PreH4 : (low_pre < high_pre)) (PreH5 : (high_pre <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (Nonneg aa low_pre high_pre )) (PreH8 : (0 <= start)) (PreH9 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH10 : (cap <= INT_MAX)) ,
  (Pool nodes_pre (start + 1 ) cap )
  **  (Fields nodes_pre start low_pre high_pre (Znth low_pre aa 0) (-1) (-1) )
|--
  EX (tree: Tree) ,
  “ ((start + 1 ) = ((start + (2 * (high_pre - low_pre ) ) ) - 1 )) ” 
  &&  “ (retval = start) ” 
  &&  “ ((Root (tree)) = start) ” 
  &&  “ (ArrayTree aa low_pre high_pre tree ) ”
  &&  (Pool nodes_pre ((start + (2 * (high_pre - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_1 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) = high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ ((low_pre + 1 ) = high_pre) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  (((a_pre + (low_pre * sizeof(INT)))) # Int  |-> (Znth low_pre aa 0))
  **  (IntArray.missing_i a_pre low_pre 0 n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) = high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_2_aux := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) = high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) = high_pre) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
  **  (IntArray.full a_pre n aa )
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_2 := algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure -> algoveri_segmenttree_build_from_array_partial_solve_wit_2_aux.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) <> high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_3_aux := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((low_pre + 1 ) <> high_pre)) (PreH2 : (0 <= low_pre)) (PreH3 : (low_pre < high_pre)) (PreH4 : (high_pre <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
|--
  “ (0 <= start) ” 
  &&  “ (start < cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((used_pre) # Int  |-> start)
  **  (Pool nodes_pre start cap )
  **  (IntArray.full a_pre n aa )
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_3 := algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure -> algoveri_segmenttree_build_from_array_partial_solve_wit_3_aux.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (0 <= low_pre) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (0 <= (start + 1 )) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (Nonneg aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= n) ” 
  &&  “ (low_pre < (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
) \/
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : ((start + 1 ) <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((-1) >= INT_MIN)) (PreH9 : (0 >= INT_MIN)) (PreH10 : ((start + 1 ) >= INT_MIN)) (PreH11 : (high_pre >= INT_MIN)) (PreH12 : (low_pre >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH15 : (0 <= low_pre)) (PreH16 : (low_pre < high_pre)) (PreH17 : (high_pre <= n)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((low_pre + 1 ) <> high_pre)) (PreH20 : (Nonneg aa low_pre high_pre )) (PreH21 : (0 <= start)) (PreH22 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH23 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (low_pre < (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= n) ” 
  &&  “ (Nonneg aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ” 
  &&  “ ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= cap) ”
).

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure_split_goal_1 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : ((start + 1 ) <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((-1) >= INT_MIN)) (PreH9 : (0 >= INT_MIN)) (PreH10 : ((start + 1 ) >= INT_MIN)) (PreH11 : (high_pre >= INT_MIN)) (PreH12 : (low_pre >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH15 : (0 <= low_pre)) (PreH16 : (low_pre < high_pre)) (PreH17 : (high_pre <= n)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((low_pre + 1 ) <> high_pre)) (PreH20 : (Nonneg aa low_pre high_pre )) (PreH21 : (0 <= start)) (PreH22 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH23 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (low_pre < (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure_split_goal_2 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : ((start + 1 ) <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((-1) >= INT_MIN)) (PreH9 : (0 >= INT_MIN)) (PreH10 : ((start + 1 ) >= INT_MIN)) (PreH11 : (high_pre >= INT_MIN)) (PreH12 : (low_pre >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH15 : (0 <= low_pre)) (PreH16 : (low_pre < high_pre)) (PreH17 : (high_pre <= n)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((low_pre + 1 ) <> high_pre)) (PreH20 : (Nonneg aa low_pre high_pre )) (PreH21 : (0 <= start)) (PreH22 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH23 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= n) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure_split_goal_3 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : ((start + 1 ) <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((-1) >= INT_MIN)) (PreH9 : (0 >= INT_MIN)) (PreH10 : ((start + 1 ) >= INT_MIN)) (PreH11 : (high_pre >= INT_MIN)) (PreH12 : (low_pre >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH15 : (0 <= low_pre)) (PreH16 : (low_pre < high_pre)) (PreH17 : (high_pre <= n)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((low_pre + 1 ) <> high_pre)) (PreH20 : (Nonneg aa low_pre high_pre )) (PreH21 : (0 <= start)) (PreH22 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH23 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (Nonneg aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure_split_goal_4 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : ((start + 1 ) <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((-1) >= INT_MIN)) (PreH9 : (0 >= INT_MIN)) (PreH10 : ((start + 1 ) >= INT_MIN)) (PreH11 : (high_pre >= INT_MIN)) (PreH12 : (low_pre >= INT_MIN)) (PreH13 : (start >= INT_MIN)) (PreH14 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH15 : (0 <= low_pre)) (PreH16 : (low_pre < high_pre)) (PreH17 : (high_pre <= n)) (PreH18 : (n <= INT_MAX)) (PreH19 : ((low_pre + 1 ) <> high_pre)) (PreH20 : (Nonneg aa low_pre high_pre )) (PreH21 : (0 <= start)) (PreH22 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH23 : (cap <= INT_MAX)) ,
  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= cap) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4_aux := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (PreH1 : (0 <= low_pre)) (PreH2 : (low_pre < high_pre)) (PreH3 : (high_pre <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((low_pre + 1 ) <> high_pre)) (PreH6 : (Nonneg aa low_pre high_pre )) (PreH7 : (0 <= start)) (PreH8 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH9 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (0 <= low_pre) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ (0 <= (start + 1 )) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (Nonneg aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= n) ” 
  &&  “ (low_pre < (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (start + 1 ))
  **  (Pool nodes_pre (start + 1 ) cap )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (-1))
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_4 := algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure -> algoveri_segmenttree_build_from_array_partial_solve_wit_4_aux.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure := 
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : (retval = (start + 1 ))) (PreH2 : ((Root (tree)) = (start + 1 ))) (PreH3 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH4 : (0 <= low_pre)) (PreH5 : (low_pre < high_pre)) (PreH6 : (high_pre <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((low_pre + 1 ) <> high_pre)) (PreH9 : (Nonneg aa low_pre high_pre )) (PreH10 : (0 <= start)) (PreH11 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH12 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ (Nonneg aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre ) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) < high_pre) ” 
  &&  “ (0 <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
) \/
(
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH10 : ((Value (tree)) <= INT_MAX)) (PreH11 : ((High (tree)) <= INT_MAX)) (PreH12 : ((Low (tree)) <= INT_MAX)) (PreH13 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= INT_MAX)) (PreH14 : ((-1) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (0 >= INT_MIN)) (PreH17 : (high_pre >= INT_MIN)) (PreH18 : (low_pre >= INT_MIN)) (PreH19 : (start >= INT_MIN)) (PreH20 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((Value (tree)) >= INT_MIN)) (PreH24 : ((High (tree)) >= INT_MIN)) (PreH25 : ((Low (tree)) >= INT_MIN)) (PreH26 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) >= INT_MIN)) (PreH27 : (retval = (start + 1 ))) (PreH28 : ((Root (tree)) = (start + 1 ))) (PreH29 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH30 : (0 <= low_pre)) (PreH31 : (low_pre < high_pre)) (PreH32 : (high_pre <= n)) (PreH33 : (n <= INT_MAX)) (PreH34 : ((low_pre + 1 ) <> high_pre)) (PreH35 : (Nonneg aa low_pre high_pre )) (PreH36 : (0 <= start)) (PreH37 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH38 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (0 <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) < high_pre) ” 
  &&  “ (Nonneg aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre ) ” 
  &&  “ (0 <= (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ”
).

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure_split_goal_1 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH10 : ((Value (tree)) <= INT_MAX)) (PreH11 : ((High (tree)) <= INT_MAX)) (PreH12 : ((Low (tree)) <= INT_MAX)) (PreH13 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= INT_MAX)) (PreH14 : ((-1) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (0 >= INT_MIN)) (PreH17 : (high_pre >= INT_MIN)) (PreH18 : (low_pre >= INT_MIN)) (PreH19 : (start >= INT_MIN)) (PreH20 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((Value (tree)) >= INT_MIN)) (PreH24 : ((High (tree)) >= INT_MIN)) (PreH25 : ((Low (tree)) >= INT_MIN)) (PreH26 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) >= INT_MIN)) (PreH27 : (retval = (start + 1 ))) (PreH28 : ((Root (tree)) = (start + 1 ))) (PreH29 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH30 : (0 <= low_pre)) (PreH31 : (low_pre < high_pre)) (PreH32 : (high_pre <= n)) (PreH33 : (n <= INT_MAX)) (PreH34 : ((low_pre + 1 ) <> high_pre)) (PreH35 : (Nonneg aa low_pre high_pre )) (PreH36 : (0 <= start)) (PreH37 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH38 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (0 <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure_split_goal_2 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH10 : ((Value (tree)) <= INT_MAX)) (PreH11 : ((High (tree)) <= INT_MAX)) (PreH12 : ((Low (tree)) <= INT_MAX)) (PreH13 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= INT_MAX)) (PreH14 : ((-1) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (0 >= INT_MIN)) (PreH17 : (high_pre >= INT_MIN)) (PreH18 : (low_pre >= INT_MIN)) (PreH19 : (start >= INT_MIN)) (PreH20 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((Value (tree)) >= INT_MIN)) (PreH24 : ((High (tree)) >= INT_MIN)) (PreH25 : ((Low (tree)) >= INT_MIN)) (PreH26 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) >= INT_MIN)) (PreH27 : (retval = (start + 1 ))) (PreH28 : ((Root (tree)) = (start + 1 ))) (PreH29 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH30 : (0 <= low_pre)) (PreH31 : (low_pre < high_pre)) (PreH32 : (high_pre <= n)) (PreH33 : (n <= INT_MAX)) (PreH34 : ((low_pre + 1 ) <> high_pre)) (PreH35 : (Nonneg aa low_pre high_pre )) (PreH36 : (0 <= start)) (PreH37 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH38 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) < high_pre) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure_split_goal_3 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH10 : ((Value (tree)) <= INT_MAX)) (PreH11 : ((High (tree)) <= INT_MAX)) (PreH12 : ((Low (tree)) <= INT_MAX)) (PreH13 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= INT_MAX)) (PreH14 : ((-1) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (0 >= INT_MIN)) (PreH17 : (high_pre >= INT_MIN)) (PreH18 : (low_pre >= INT_MIN)) (PreH19 : (start >= INT_MIN)) (PreH20 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((Value (tree)) >= INT_MIN)) (PreH24 : ((High (tree)) >= INT_MIN)) (PreH25 : ((Low (tree)) >= INT_MIN)) (PreH26 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) >= INT_MIN)) (PreH27 : (retval = (start + 1 ))) (PreH28 : ((Root (tree)) = (start + 1 ))) (PreH29 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH30 : (0 <= low_pre)) (PreH31 : (low_pre < high_pre)) (PreH32 : (high_pre <= n)) (PreH33 : (n <= INT_MAX)) (PreH34 : ((low_pre + 1 ) <> high_pre)) (PreH35 : (Nonneg aa low_pre high_pre )) (PreH36 : (0 <= start)) (PreH37 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH38 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (Nonneg aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre ) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure_split_goal_4 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : ((-1) <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (0 <= INT_MAX)) (PreH4 : (high_pre <= INT_MAX)) (PreH5 : (low_pre <= INT_MAX)) (PreH6 : (start <= INT_MAX)) (PreH7 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) <= INT_MAX)) (PreH8 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH9 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH10 : ((Value (tree)) <= INT_MAX)) (PreH11 : ((High (tree)) <= INT_MAX)) (PreH12 : ((Low (tree)) <= INT_MAX)) (PreH13 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) <= INT_MAX)) (PreH14 : ((-1) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (0 >= INT_MIN)) (PreH17 : (high_pre >= INT_MIN)) (PreH18 : (low_pre >= INT_MIN)) (PreH19 : (start >= INT_MIN)) (PreH20 : ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) >= INT_MIN)) (PreH21 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH22 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH23 : ((Value (tree)) >= INT_MIN)) (PreH24 : ((High (tree)) >= INT_MIN)) (PreH25 : ((Low (tree)) >= INT_MIN)) (PreH26 : ((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) >= INT_MIN)) (PreH27 : (retval = (start + 1 ))) (PreH28 : ((Root (tree)) = (start + 1 ))) (PreH29 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH30 : (0 <= low_pre)) (PreH31 : (low_pre < high_pre)) (PreH32 : (high_pre <= n)) (PreH33 : (n <= INT_MAX)) (PreH34 : ((low_pre + 1 ) <> high_pre)) (PreH35 : (Nonneg aa low_pre high_pre )) (PreH36 : (0 <= start)) (PreH37 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH38 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((( &( "mid" ) )) # Int  |-> (low_pre + ((high_pre - low_pre ) ÷ 2 ) ))
  **  ((( &( "id" ) )) # Int  |-> start)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "low" ) )) # Int  |-> low_pre)
  **  ((( &( "high" ) )) # Int  |-> high_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "used" ) )) # Ptr  |-> used_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (0 <= (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ”
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5_aux := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (PreH1 : (retval = (start + 1 ))) (PreH2 : ((Root (tree)) = (start + 1 ))) (PreH3 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH4 : (0 <= low_pre)) (PreH5 : (low_pre < high_pre)) (PreH6 : (high_pre <= n)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((low_pre + 1 ) <> high_pre)) (PreH9 : (Nonneg aa low_pre high_pre )) (PreH10 : (0 <= start)) (PreH11 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH12 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
|--
  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ” 
  &&  “ (0 <= (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ (Nonneg aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre ) ” 
  &&  “ ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) < high_pre) ” 
  &&  “ (0 <= (low_pre + ((high_pre - low_pre ) ÷ 2 ) )) ” 
  &&  “ (retval = (start + 1 )) ” 
  &&  “ ((Root (tree)) = (start + 1 )) ” 
  &&  “ (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree ) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))
  **  (Pool nodes_pre (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (-1))
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_5 := algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure -> algoveri_segmenttree_build_from_array_partial_solve_wit_5_aux.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_6 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (tree_2: Tree) (retval_2: Z) (PreH1 : (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH2 : ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH3 : (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 )) (PreH4 : (retval = (start + 1 ))) (PreH5 : ((Root (tree)) = (start + 1 ))) (PreH6 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH7 : (0 <= low_pre)) (PreH8 : (low_pre < high_pre)) (PreH9 : (high_pre <= n)) (PreH10 : (n <= INT_MAX)) (PreH11 : ((low_pre + 1 ) <> high_pre)) (PreH12 : (Nonneg aa low_pre high_pre )) (PreH13 : (0 <= start)) (PreH14 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH15 : (cap <= INT_MAX)) ,
  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
|--
  “ (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 ) ” 
  &&  “ (retval = (start + 1 )) ” 
  &&  “ ((Root (tree)) = (start + 1 )) ” 
  &&  “ (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree ) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_7 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (tree_2: Tree) (retval_2: Z) (PreH1 : (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH2 : ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH3 : (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 )) (PreH4 : (retval = (start + 1 ))) (PreH5 : ((Root (tree)) = (start + 1 ))) (PreH6 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH7 : (0 <= low_pre)) (PreH8 : (low_pre < high_pre)) (PreH9 : (high_pre <= n)) (PreH10 : (n <= INT_MAX)) (PreH11 : ((low_pre + 1 ) <> high_pre)) (PreH12 : (Nonneg aa low_pre high_pre )) (PreH13 : (0 <= start)) (PreH14 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH15 : (cap <= INT_MAX)) ,
  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
|--
  “ (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 ) ” 
  &&  “ (retval = (start + 1 )) ” 
  &&  “ ((Root (tree)) = (start + 1 )) ” 
  &&  “ (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree ) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((&(((nodes_pre + (retval_2 * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
.

Definition algoveri_segmenttree_build_from_array_partial_solve_wit_8 := 
forall (used_pre: Z) (nodes_pre: Z) (high_pre: Z) (low_pre: Z) (a_pre: Z) (cap: Z) (start: Z) (n: Z) (aa: (@list Z)) (tree: Tree) (retval: Z) (tree_2: Tree) (retval_2: Z) (PreH1 : (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH2 : ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ))) (PreH3 : (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 )) (PreH4 : (retval = (start + 1 ))) (PreH5 : ((Root (tree)) = (start + 1 ))) (PreH6 : (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree )) (PreH7 : (0 <= low_pre)) (PreH8 : (low_pre < high_pre)) (PreH9 : (high_pre <= n)) (PreH10 : (n <= INT_MAX)) (PreH11 : ((low_pre + 1 ) <> high_pre)) (PreH12 : (Nonneg aa low_pre high_pre )) (PreH13 : (0 <= start)) (PreH14 : (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap)) (PreH15 : (cap <= INT_MAX)) ,
  ((&(((nodes_pre + (retval_2 * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
|--
  “ (retval_2 = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ ((Root (tree_2)) = (((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 )) ” 
  &&  “ (ArrayTree aa (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) high_pre tree_2 ) ” 
  &&  “ (retval = (start + 1 )) ” 
  &&  “ ((Root (tree)) = (start + 1 )) ” 
  &&  “ (ArrayTree aa low_pre (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) tree ) ” 
  &&  “ (0 <= low_pre) ” 
  &&  “ (low_pre < high_pre) ” 
  &&  “ (high_pre <= n) ” 
  &&  “ (n <= INT_MAX) ” 
  &&  “ ((low_pre + 1 ) <> high_pre) ” 
  &&  “ (Nonneg aa low_pre high_pre ) ” 
  &&  “ (0 <= start) ” 
  &&  “ (((start + (2 * (high_pre - low_pre ) ) ) - 1 ) <= cap) ” 
  &&  “ (cap <= INT_MAX) ”
  &&  ((&(((nodes_pre + (retval_2 * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree_2)))
  **  ((&(((nodes_pre + (retval * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  (IntArray.full a_pre n aa )
  **  ((used_pre) # Int  |-> (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ))
  **  (Pool nodes_pre (((((start + 1 ) + (2 * ((low_pre + ((high_pre - low_pre ) ÷ 2 ) ) - low_pre ) ) ) - 1 ) + (2 * (high_pre - (low_pre + ((high_pre - low_pre ) ÷ 2 ) ) ) ) ) - 1 ) cap )
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree_2)))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree_2)))))
  **  ((&(((nodes_pre + ((Root (tree_2)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree_2)))))
  **  (HeapTree nodes_pre (Left (tree_2)) )
  **  (HeapTree nodes_pre (Right (tree_2)) )
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + ((Root (tree)) * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> low_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> high_pre)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> 0)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> retval)
  **  ((&(((nodes_pre + (start * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> retval_2)
.

(*----- Function algoveri_segmenttree_query -----*)

Definition algoveri_segmenttree_query_safety_wit_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= ql_pre)) (PreH2 : (qr_pre > (Low (tree)))) (PreH3 : (root_pre = (Root (tree)))) (PreH4 : (ql_pre < qr_pre)) (PreH5 : (0 <= root_pre)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (((-INT_MAX) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((-INT_MAX) - 1 )) ”
.

Definition algoveri_segmenttree_query_safety_wit_2 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (qr_pre <= (Low (tree)))) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (ql_pre < qr_pre)) (PreH4 : (0 <= root_pre)) (PreH5 : (root_pre <= INT_MAX)) (PreH6 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (((-INT_MAX) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((-INT_MAX) - 1 )) ”
.

Definition algoveri_segmenttree_query_safety_wit_3 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= ql_pre)) (PreH2 : (qr_pre > (Low (tree)))) (PreH3 : (root_pre = (Root (tree)))) (PreH4 : (ql_pre < qr_pre)) (PreH5 : (0 <= root_pre)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (INT_MAX <> (INT_MIN)) ”
.

Definition algoveri_segmenttree_query_safety_wit_4 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (qr_pre <= (Low (tree)))) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (ql_pre < qr_pre)) (PreH4 : (0 <= root_pre)) (PreH5 : (root_pre <= INT_MAX)) (PreH6 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (INT_MAX <> (INT_MIN)) ”
.

Definition algoveri_segmenttree_query_safety_wit_5 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (qr_pre <= (Low (tree)))) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (ql_pre < qr_pre)) (PreH4 : (0 <= root_pre)) (PreH5 : (root_pre <= INT_MAX)) (PreH6 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (INT_MAX <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= INT_MAX) ”
.

Definition algoveri_segmenttree_query_safety_wit_6 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= ql_pre)) (PreH2 : (qr_pre > (Low (tree)))) (PreH3 : (root_pre = (Root (tree)))) (PreH4 : (ql_pre < qr_pre)) (PreH5 : (0 <= root_pre)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (INT_MAX <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= INT_MAX) ”
.

Definition algoveri_segmenttree_query_safety_wit_7 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (qr_pre <= (Low (tree)))) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (ql_pre < qr_pre)) (PreH4 : (0 <= root_pre)) (PreH5 : (root_pre <= INT_MAX)) (PreH6 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_segmenttree_query_safety_wit_8 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= ql_pre)) (PreH2 : (qr_pre > (Low (tree)))) (PreH3 : (root_pre = (Root (tree)))) (PreH4 : (ql_pre < qr_pre)) (PreH5 : (0 <= root_pre)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (Valid tree )) ,
  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition algoveri_segmenttree_query_entail_wit_1 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (Valid tree )) (PreH3 : (ql_pre < qr_pre)) ,
  (HeapTree nodes_pre tree )
|--
  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (Valid tree )) (PreH3 : (ql_pre < qr_pre)) ,
  (HeapTree nodes_pre tree )
|--
  “ (root_pre <= INT_MAX) ” 
  &&  “ (0 <= root_pre) ”
  &&  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
).

Definition algoveri_segmenttree_query_entail_wit_1_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (Valid tree )) (PreH3 : (ql_pre < qr_pre)) ,
  (HeapTree nodes_pre tree )
|--
  “ (root_pre <= INT_MAX) ”
.

Definition algoveri_segmenttree_query_entail_wit_1_split_goal_2 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (Valid tree )) (PreH3 : (ql_pre < qr_pre)) ,
  (HeapTree nodes_pre tree )
|--
  “ (0 <= root_pre) ”
.

Definition algoveri_segmenttree_query_entail_wit_1_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (root_pre = (Root (tree)))) (PreH2 : (Valid tree )) (PreH3 : (ql_pre < qr_pre)) ,
  (HeapTree nodes_pre tree )
|--
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition algoveri_segmenttree_query_return_wit_1 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Zmax (retval_2) (retval_3)))) (PreH2 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH3 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH4 : (ql_pre > (Low (tree)))) (PreH5 : ((High (tree)) > ql_pre)) (PreH6 : (qr_pre > (Low (tree)))) (PreH7 : (root_pre = (Root (tree)))) (PreH8 : (ql_pre < qr_pre)) (PreH9 : (0 <= root_pre)) (PreH10 : (root_pre <= INT_MAX)) (PreH11 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : (ql_pre > (Low (tree)))) (PreH15 : ((High (tree)) > ql_pre)) (PreH16 : (qr_pre > (Low (tree)))) (PreH17 : (root_pre = (Root (tree)))) (PreH18 : (ql_pre < qr_pre)) (PreH19 : (0 <= root_pre)) (PreH20 : (root_pre <= INT_MAX)) (PreH21 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition algoveri_segmenttree_query_return_wit_1_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : (ql_pre > (Low (tree)))) (PreH15 : ((High (tree)) > ql_pre)) (PreH16 : (qr_pre > (Low (tree)))) (PreH17 : (root_pre = (Root (tree)))) (PreH18 : (ql_pre < qr_pre)) (PreH19 : (0 <= root_pre)) (PreH20 : (root_pre <= INT_MAX)) (PreH21 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
.

Definition algoveri_segmenttree_query_return_wit_1_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : (ql_pre > (Low (tree)))) (PreH15 : ((High (tree)) > ql_pre)) (PreH16 : (qr_pre > (Low (tree)))) (PreH17 : (root_pre = (Root (tree)))) (PreH18 : (ql_pre < qr_pre)) (PreH19 : (0 <= root_pre)) (PreH20 : (root_pre <= INT_MAX)) (PreH21 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  (HeapTree nodes_pre tree )
.

Definition algoveri_segmenttree_query_return_wit_2 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Zmax (retval_2) (retval_3)))) (PreH2 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH3 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH4 : ((High (tree)) > qr_pre)) (PreH5 : (ql_pre <= (Low (tree)))) (PreH6 : ((High (tree)) > ql_pre)) (PreH7 : (qr_pre > (Low (tree)))) (PreH8 : (root_pre = (Root (tree)))) (PreH9 : (ql_pre < qr_pre)) (PreH10 : (0 <= root_pre)) (PreH11 : (root_pre <= INT_MAX)) (PreH12 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : ((High (tree)) > qr_pre)) (PreH15 : (ql_pre <= (Low (tree)))) (PreH16 : ((High (tree)) > ql_pre)) (PreH17 : (qr_pre > (Low (tree)))) (PreH18 : (root_pre = (Root (tree)))) (PreH19 : (ql_pre < qr_pre)) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition algoveri_segmenttree_query_return_wit_2_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : ((High (tree)) > qr_pre)) (PreH15 : (ql_pre <= (Low (tree)))) (PreH16 : ((High (tree)) > ql_pre)) (PreH17 : (qr_pre > (Low (tree)))) (PreH18 : (root_pre = (Root (tree)))) (PreH19 : (ql_pre < qr_pre)) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult tree ql_pre qr_pre retval ) ”
.

Definition algoveri_segmenttree_query_return_wit_2_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (retval = (Zmax (retval_2) (retval_3)))) (PreH12 : (QueryResult (Right (tree)) ql_pre qr_pre retval_3 )) (PreH13 : (QueryResult (Left (tree)) ql_pre qr_pre retval_2 )) (PreH14 : ((High (tree)) > qr_pre)) (PreH15 : (ql_pre <= (Low (tree)))) (PreH16 : ((High (tree)) > ql_pre)) (PreH17 : (qr_pre > (Low (tree)))) (PreH18 : (root_pre = (Root (tree)))) (PreH19 : (ql_pre < qr_pre)) (PreH20 : (0 <= root_pre)) (PreH21 : (root_pre <= INT_MAX)) (PreH22 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  (HeapTree nodes_pre tree )
.

Definition algoveri_segmenttree_query_return_wit_3 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= qr_pre)) (PreH2 : (ql_pre <= (Low (tree)))) (PreH3 : ((High (tree)) > ql_pre)) (PreH4 : (qr_pre > (Low (tree)))) (PreH5 : (root_pre = (Root (tree)))) (PreH6 : (ql_pre < qr_pre)) (PreH7 : (0 <= root_pre)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre (Value (tree)) ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= qr_pre)) (PreH12 : (ql_pre <= (Low (tree)))) (PreH13 : ((High (tree)) > ql_pre)) (PreH14 : (qr_pre > (Low (tree)))) (PreH15 : (root_pre = (Root (tree)))) (PreH16 : (ql_pre < qr_pre)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre (Value (tree)) ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition algoveri_segmenttree_query_return_wit_3_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= qr_pre)) (PreH12 : (ql_pre <= (Low (tree)))) (PreH13 : ((High (tree)) > ql_pre)) (PreH14 : (qr_pre > (Low (tree)))) (PreH15 : (root_pre = (Root (tree)))) (PreH16 : (ql_pre < qr_pre)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre (Value (tree)) ) ”
.

Definition algoveri_segmenttree_query_return_wit_3_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= qr_pre)) (PreH12 : (ql_pre <= (Low (tree)))) (PreH13 : ((High (tree)) > ql_pre)) (PreH14 : (qr_pre > (Low (tree)))) (PreH15 : (root_pre = (Root (tree)))) (PreH16 : (ql_pre < qr_pre)) (PreH17 : (0 <= root_pre)) (PreH18 : (root_pre <= INT_MAX)) (PreH19 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition algoveri_segmenttree_query_return_wit_4 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (qr_pre <= (Low (tree)))) (PreH2 : (root_pre = (Root (tree)))) (PreH3 : (ql_pre < qr_pre)) (PreH4 : (0 <= root_pre)) (PreH5 : (root_pre <= INT_MAX)) (PreH6 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (qr_pre <= (Low (tree)))) (PreH12 : (root_pre = (Root (tree)))) (PreH13 : (ql_pre < qr_pre)) (PreH14 : (0 <= root_pre)) (PreH15 : (root_pre <= INT_MAX)) (PreH16 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition algoveri_segmenttree_query_return_wit_4_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (qr_pre <= (Low (tree)))) (PreH12 : (root_pre = (Root (tree)))) (PreH13 : (ql_pre < qr_pre)) (PreH14 : (0 <= root_pre)) (PreH15 : (root_pre <= INT_MAX)) (PreH16 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
.

Definition algoveri_segmenttree_query_return_wit_4_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : (qr_pre <= (Low (tree)))) (PreH12 : (root_pre = (Root (tree)))) (PreH13 : (ql_pre < qr_pre)) (PreH14 : (0 <= root_pre)) (PreH15 : (root_pre <= INT_MAX)) (PreH16 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition algoveri_segmenttree_query_return_wit_5 := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) <= ql_pre)) (PreH2 : (qr_pre > (Low (tree)))) (PreH3 : (root_pre = (Root (tree)))) (PreH4 : (ql_pre < qr_pre)) (PreH5 : (0 <= root_pre)) (PreH6 : (root_pre <= INT_MAX)) (PreH7 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
  &&  (HeapTree nodes_pre tree )
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= ql_pre)) (PreH12 : (qr_pre > (Low (tree)))) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (ql_pre < qr_pre)) (PreH15 : (0 <= root_pre)) (PreH16 : (root_pre <= INT_MAX)) (PreH17 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
  &&  (HeapTree nodes_pre tree )
).

Definition algoveri_segmenttree_query_return_wit_5_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= ql_pre)) (PreH12 : (qr_pre > (Low (tree)))) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (ql_pre < qr_pre)) (PreH15 : (0 <= root_pre)) (PreH16 : (root_pre <= INT_MAX)) (PreH17 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (QueryResult tree ql_pre qr_pre ((-INT_MAX) - 1 ) ) ”
.

Definition algoveri_segmenttree_query_return_wit_5_split_goal_spatial := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH7 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH8 : ((Value (tree)) >= INT_MIN)) (PreH9 : ((High (tree)) >= INT_MIN)) (PreH10 : ((Low (tree)) >= INT_MIN)) (PreH11 : ((High (tree)) <= ql_pre)) (PreH12 : (qr_pre > (Low (tree)))) (PreH13 : (root_pre = (Root (tree)))) (PreH14 : (ql_pre < qr_pre)) (PreH15 : (0 <= root_pre)) (PreH16 : (root_pre <= INT_MAX)) (PreH17 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  (HeapTree nodes_pre tree )
.

Definition algoveri_segmenttree_query_partial_solve_wit_1_pure := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (ql_pre > (Low (tree)))) (PreH2 : ((High (tree)) > ql_pre)) (PreH3 : (qr_pre > (Low (tree)))) (PreH4 : (root_pre = (Root (tree)))) (PreH5 : (ql_pre < qr_pre)) (PreH6 : (0 <= root_pre)) (PreH7 : (root_pre <= INT_MAX)) (PreH8 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Left (tree)) ) ”
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH10 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH11 : ((Value (tree)) >= INT_MIN)) (PreH12 : ((High (tree)) >= INT_MIN)) (PreH13 : ((Low (tree)) >= INT_MIN)) (PreH14 : (qr_pre >= INT_MIN)) (PreH15 : (ql_pre >= INT_MIN)) (PreH16 : (root_pre >= INT_MIN)) (PreH17 : (ql_pre > (Low (tree)))) (PreH18 : ((High (tree)) > ql_pre)) (PreH19 : (qr_pre > (Low (tree)))) (PreH20 : (root_pre = (Root (tree)))) (PreH21 : (ql_pre < qr_pre)) (PreH22 : (0 <= root_pre)) (PreH23 : (root_pre <= INT_MAX)) (PreH24 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Left (tree)) ) ”
).

Definition algoveri_segmenttree_query_partial_solve_wit_1_pure_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH10 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH11 : ((Value (tree)) >= INT_MIN)) (PreH12 : ((High (tree)) >= INT_MIN)) (PreH13 : ((Low (tree)) >= INT_MIN)) (PreH14 : (qr_pre >= INT_MIN)) (PreH15 : (ql_pre >= INT_MIN)) (PreH16 : (root_pre >= INT_MIN)) (PreH17 : (ql_pre > (Low (tree)))) (PreH18 : ((High (tree)) > ql_pre)) (PreH19 : (qr_pre > (Low (tree)))) (PreH20 : (root_pre = (Root (tree)))) (PreH21 : (ql_pre < qr_pre)) (PreH22 : (0 <= root_pre)) (PreH23 : (root_pre <= INT_MAX)) (PreH24 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Left (tree)) ) ”
.

Definition algoveri_segmenttree_query_partial_solve_wit_1_aux := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : (ql_pre > (Low (tree)))) (PreH2 : ((High (tree)) > ql_pre)) (PreH3 : (qr_pre > (Low (tree)))) (PreH4 : (root_pre = (Root (tree)))) (PreH5 : (ql_pre < qr_pre)) (PreH6 : (0 <= root_pre)) (PreH7 : (root_pre <= INT_MAX)) (PreH8 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Left (tree)) ) ” 
  &&  “ (ql_pre > (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition algoveri_segmenttree_query_partial_solve_wit_1 := algoveri_segmenttree_query_partial_solve_wit_1_pure -> algoveri_segmenttree_query_partial_solve_wit_1_aux.

Definition algoveri_segmenttree_query_partial_solve_wit_2_pure := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) > qr_pre)) (PreH2 : (ql_pre <= (Low (tree)))) (PreH3 : ((High (tree)) > ql_pre)) (PreH4 : (qr_pre > (Low (tree)))) (PreH5 : (root_pre = (Root (tree)))) (PreH6 : (ql_pre < qr_pre)) (PreH7 : (0 <= root_pre)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Left (tree)) ) ”
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH10 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH11 : ((Value (tree)) >= INT_MIN)) (PreH12 : ((High (tree)) >= INT_MIN)) (PreH13 : ((Low (tree)) >= INT_MIN)) (PreH14 : (qr_pre >= INT_MIN)) (PreH15 : (ql_pre >= INT_MIN)) (PreH16 : (root_pre >= INT_MIN)) (PreH17 : ((High (tree)) > qr_pre)) (PreH18 : (ql_pre <= (Low (tree)))) (PreH19 : ((High (tree)) > ql_pre)) (PreH20 : (qr_pre > (Low (tree)))) (PreH21 : (root_pre = (Root (tree)))) (PreH22 : (ql_pre < qr_pre)) (PreH23 : (0 <= root_pre)) (PreH24 : (root_pre <= INT_MAX)) (PreH25 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Left (tree)) ) ”
).

Definition algoveri_segmenttree_query_partial_solve_wit_2_pure_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH10 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH11 : ((Value (tree)) >= INT_MIN)) (PreH12 : ((High (tree)) >= INT_MIN)) (PreH13 : ((Low (tree)) >= INT_MIN)) (PreH14 : (qr_pre >= INT_MIN)) (PreH15 : (ql_pre >= INT_MIN)) (PreH16 : (root_pre >= INT_MIN)) (PreH17 : ((High (tree)) > qr_pre)) (PreH18 : (ql_pre <= (Low (tree)))) (PreH19 : ((High (tree)) > ql_pre)) (PreH20 : (qr_pre > (Low (tree)))) (PreH21 : (root_pre = (Root (tree)))) (PreH22 : (ql_pre < qr_pre)) (PreH23 : (0 <= root_pre)) (PreH24 : (root_pre <= INT_MAX)) (PreH25 : (Valid tree )) ,
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Left (tree)) ) ”
.

Definition algoveri_segmenttree_query_partial_solve_wit_2_aux := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (PreH1 : ((High (tree)) > qr_pre)) (PreH2 : (ql_pre <= (Low (tree)))) (PreH3 : ((High (tree)) > ql_pre)) (PreH4 : (qr_pre > (Low (tree)))) (PreH5 : (root_pre = (Root (tree)))) (PreH6 : (ql_pre < qr_pre)) (PreH7 : (0 <= root_pre)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (Valid tree )) ,
  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Left (tree)) )
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Left (tree)))) = (Root ((Left (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Left (tree)) ) ” 
  &&  “ ((High (tree)) > qr_pre) ” 
  &&  “ (ql_pre <= (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
.

Definition algoveri_segmenttree_query_partial_solve_wit_2 := algoveri_segmenttree_query_partial_solve_wit_2_pure -> algoveri_segmenttree_query_partial_solve_wit_2_aux.

Definition algoveri_segmenttree_query_partial_solve_wit_3_pure := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH2 : (ql_pre > (Low (tree)))) (PreH3 : ((High (tree)) > ql_pre)) (PreH4 : (qr_pre > (Low (tree)))) (PreH5 : (root_pre = (Root (tree)))) (PreH6 : (ql_pre < qr_pre)) (PreH7 : (0 <= root_pre)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Right (tree)) ) ”
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH11 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH12 : ((Value (tree)) >= INT_MIN)) (PreH13 : ((High (tree)) >= INT_MIN)) (PreH14 : ((Low (tree)) >= INT_MIN)) (PreH15 : (qr_pre >= INT_MIN)) (PreH16 : (ql_pre >= INT_MIN)) (PreH17 : (root_pre >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH20 : (ql_pre > (Low (tree)))) (PreH21 : ((High (tree)) > ql_pre)) (PreH22 : (qr_pre > (Low (tree)))) (PreH23 : (root_pre = (Root (tree)))) (PreH24 : (ql_pre < qr_pre)) (PreH25 : (0 <= root_pre)) (PreH26 : (root_pre <= INT_MAX)) (PreH27 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Right (tree)) ) ”
).

Definition algoveri_segmenttree_query_partial_solve_wit_3_pure_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH11 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH12 : ((Value (tree)) >= INT_MIN)) (PreH13 : ((High (tree)) >= INT_MIN)) (PreH14 : ((Low (tree)) >= INT_MIN)) (PreH15 : (qr_pre >= INT_MIN)) (PreH16 : (ql_pre >= INT_MIN)) (PreH17 : (root_pre >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH20 : (ql_pre > (Low (tree)))) (PreH21 : ((High (tree)) > ql_pre)) (PreH22 : (qr_pre > (Low (tree)))) (PreH23 : (root_pre = (Root (tree)))) (PreH24 : (ql_pre < qr_pre)) (PreH25 : (0 <= root_pre)) (PreH26 : (root_pre <= INT_MAX)) (PreH27 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Right (tree)) ) ”
.

Definition algoveri_segmenttree_query_partial_solve_wit_3_aux := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH2 : (ql_pre > (Low (tree)))) (PreH3 : ((High (tree)) > ql_pre)) (PreH4 : (qr_pre > (Low (tree)))) (PreH5 : (root_pre = (Root (tree)))) (PreH6 : (ql_pre < qr_pre)) (PreH7 : (0 <= root_pre)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (Valid tree )) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Right (tree)) ) ” 
  &&  “ (QueryResult (Left (tree)) ql_pre qr_pre retval ) ” 
  &&  “ (ql_pre > (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
.

Definition algoveri_segmenttree_query_partial_solve_wit_3 := algoveri_segmenttree_query_partial_solve_wit_3_pure -> algoveri_segmenttree_query_partial_solve_wit_3_aux.

Definition algoveri_segmenttree_query_partial_solve_wit_4_pure := 
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH2 : ((High (tree)) > qr_pre)) (PreH3 : (ql_pre <= (Low (tree)))) (PreH4 : ((High (tree)) > ql_pre)) (PreH5 : (qr_pre > (Low (tree)))) (PreH6 : (root_pre = (Root (tree)))) (PreH7 : (ql_pre < qr_pre)) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Right (tree)) ) ”
) \/
(
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH11 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH12 : ((Value (tree)) >= INT_MIN)) (PreH13 : ((High (tree)) >= INT_MIN)) (PreH14 : ((Low (tree)) >= INT_MIN)) (PreH15 : (qr_pre >= INT_MIN)) (PreH16 : (ql_pre >= INT_MIN)) (PreH17 : (root_pre >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH20 : ((High (tree)) > qr_pre)) (PreH21 : (ql_pre <= (Low (tree)))) (PreH22 : ((High (tree)) > ql_pre)) (PreH23 : (qr_pre > (Low (tree)))) (PreH24 : (root_pre = (Root (tree)))) (PreH25 : (ql_pre < qr_pre)) (PreH26 : (0 <= root_pre)) (PreH27 : (root_pre <= INT_MAX)) (PreH28 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Right (tree)) ) ”
).

Definition algoveri_segmenttree_query_partial_solve_wit_4_pure_split_goal_1 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : ((Root ((Right (tree)))) <= INT_MAX)) (PreH2 : ((Root ((Left (tree)))) <= INT_MAX)) (PreH3 : ((Value (tree)) <= INT_MAX)) (PreH4 : ((High (tree)) <= INT_MAX)) (PreH5 : ((Low (tree)) <= INT_MAX)) (PreH6 : (qr_pre <= INT_MAX)) (PreH7 : (ql_pre <= INT_MAX)) (PreH8 : (root_pre <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : ((Root ((Right (tree)))) >= INT_MIN)) (PreH11 : ((Root ((Left (tree)))) >= INT_MIN)) (PreH12 : ((Value (tree)) >= INT_MIN)) (PreH13 : ((High (tree)) >= INT_MIN)) (PreH14 : ((Low (tree)) >= INT_MIN)) (PreH15 : (qr_pre >= INT_MIN)) (PreH16 : (ql_pre >= INT_MIN)) (PreH17 : (root_pre >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH20 : ((High (tree)) > qr_pre)) (PreH21 : (ql_pre <= (Low (tree)))) (PreH22 : ((High (tree)) > ql_pre)) (PreH23 : (qr_pre > (Low (tree)))) (PreH24 : (root_pre = (Root (tree)))) (PreH25 : (ql_pre < qr_pre)) (PreH26 : (0 <= root_pre)) (PreH27 : (root_pre <= INT_MAX)) (PreH28 : (Valid tree )) ,
  ((( &( "right" ) )) # Int  |->_)
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((( &( "left" ) )) # Int  |-> retval)
  **  ((( &( "root" ) )) # Int  |-> root_pre)
  **  ((( &( "nodes" ) )) # Ptr  |-> nodes_pre)
  **  ((( &( "ql" ) )) # Int  |-> ql_pre)
  **  ((( &( "qr" ) )) # Int  |-> qr_pre)
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ (Valid (Right (tree)) ) ”
.

Definition algoveri_segmenttree_query_partial_solve_wit_4_aux := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (PreH1 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH2 : ((High (tree)) > qr_pre)) (PreH3 : (ql_pre <= (Low (tree)))) (PreH4 : ((High (tree)) > ql_pre)) (PreH5 : (qr_pre > (Low (tree)))) (PreH6 : (root_pre = (Root (tree)))) (PreH7 : (ql_pre < qr_pre)) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (Valid tree )) ,
  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
  **  (HeapTree nodes_pre (Right (tree)) )
|--
  “ ((Root ((Right (tree)))) = (Root ((Right (tree))))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (Valid (Right (tree)) ) ” 
  &&  “ (QueryResult (Left (tree)) ql_pre qr_pre retval ) ” 
  &&  “ ((High (tree)) > qr_pre) ” 
  &&  “ (ql_pre <= (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
.

Definition algoveri_segmenttree_query_partial_solve_wit_4 := algoveri_segmenttree_query_partial_solve_wit_4_pure -> algoveri_segmenttree_query_partial_solve_wit_4_aux.

Definition algoveri_segmenttree_query_partial_solve_wit_5 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (retval_2: Z) (PreH1 : (QueryResult (Right (tree)) ql_pre qr_pre retval_2 )) (PreH2 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH3 : (ql_pre > (Low (tree)))) (PreH4 : ((High (tree)) > ql_pre)) (PreH5 : (qr_pre > (Low (tree)))) (PreH6 : (root_pre = (Root (tree)))) (PreH7 : (ql_pre < qr_pre)) (PreH8 : (0 <= root_pre)) (PreH9 : (root_pre <= INT_MAX)) (PreH10 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult (Right (tree)) ql_pre qr_pre retval_2 ) ” 
  &&  “ (QueryResult (Left (tree)) ql_pre qr_pre retval ) ” 
  &&  “ (ql_pre > (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
.

Definition algoveri_segmenttree_query_partial_solve_wit_6 := 
forall (qr_pre: Z) (ql_pre: Z) (root_pre: Z) (nodes_pre: Z) (tree: Tree) (retval: Z) (retval_2: Z) (PreH1 : (QueryResult (Right (tree)) ql_pre qr_pre retval_2 )) (PreH2 : (QueryResult (Left (tree)) ql_pre qr_pre retval )) (PreH3 : ((High (tree)) > qr_pre)) (PreH4 : (ql_pre <= (Low (tree)))) (PreH5 : ((High (tree)) > ql_pre)) (PreH6 : (qr_pre > (Low (tree)))) (PreH7 : (root_pre = (Root (tree)))) (PreH8 : (ql_pre < qr_pre)) (PreH9 : (0 <= root_pre)) (PreH10 : (root_pre <= INT_MAX)) (PreH11 : (Valid tree )) ,
  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
|--
  “ (QueryResult (Right (tree)) ql_pre qr_pre retval_2 ) ” 
  &&  “ (QueryResult (Left (tree)) ql_pre qr_pre retval ) ” 
  &&  “ ((High (tree)) > qr_pre) ” 
  &&  “ (ql_pre <= (Low (tree))) ” 
  &&  “ ((High (tree)) > ql_pre) ” 
  &&  “ (qr_pre > (Low (tree))) ” 
  &&  “ (root_pre = (Root (tree))) ” 
  &&  “ (ql_pre < qr_pre) ” 
  &&  “ (0 <= root_pre) ” 
  &&  “ (root_pre <= INT_MAX) ” 
  &&  “ (Valid tree ) ”
  &&  (HeapTree nodes_pre (Right (tree)) )
  **  (HeapTree nodes_pre (Left (tree)) )
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "low")) # Int  |-> (Low (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "high")) # Int  |-> (High (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "val")) # Int  |-> (Value (tree)))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "left")) # Int  |-> (Root ((Left (tree)))))
  **  ((&(((nodes_pre + (root_pre * sizeof( "SegmentNode" ))))  # "SegmentNode" ->ₛ "right")) # Int  |-> (Root ((Right (tree)))))
.

Module Type VC_Correct.


Axiom proof_of_imax_return_wit_1 : imax_return_wit_1.
Axiom proof_of_imax_return_wit_2 : imax_return_wit_2.
Axiom proof_of_new_segment_node_safety_wit_1 : new_segment_node_safety_wit_1.
Axiom proof_of_new_segment_node_safety_wit_2 : new_segment_node_safety_wit_2.
Axiom proof_of_new_segment_node_safety_wit_3 : new_segment_node_safety_wit_3.
Axiom proof_of_new_segment_node_safety_wit_4 : new_segment_node_safety_wit_4.
Axiom proof_of_new_segment_node_safety_wit_5 : new_segment_node_safety_wit_5.
Axiom proof_of_new_segment_node_safety_wit_6 : new_segment_node_safety_wit_6.
Axiom proof_of_new_segment_node_entail_wit_1 : new_segment_node_entail_wit_1.
Axiom proof_of_new_segment_node_return_wit_1 : new_segment_node_return_wit_1.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_1 : algoveri_segmenttree_build_from_array_safety_wit_1.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_2 : algoveri_segmenttree_build_from_array_safety_wit_2.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_3 : algoveri_segmenttree_build_from_array_safety_wit_3.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_4 : algoveri_segmenttree_build_from_array_safety_wit_4.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_5 : algoveri_segmenttree_build_from_array_safety_wit_5.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_6 : algoveri_segmenttree_build_from_array_safety_wit_6.
Axiom proof_of_algoveri_segmenttree_build_from_array_safety_wit_7 : algoveri_segmenttree_build_from_array_safety_wit_7.
Axiom proof_of_algoveri_segmenttree_build_from_array_entail_wit_1 : algoveri_segmenttree_build_from_array_entail_wit_1.
Axiom proof_of_algoveri_segmenttree_build_from_array_return_wit_1 : algoveri_segmenttree_build_from_array_return_wit_1.
Axiom proof_of_algoveri_segmenttree_build_from_array_return_wit_2 : algoveri_segmenttree_build_from_array_return_wit_2.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_1 : algoveri_segmenttree_build_from_array_partial_solve_wit_1.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_2 : algoveri_segmenttree_build_from_array_partial_solve_wit_2.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_3 : algoveri_segmenttree_build_from_array_partial_solve_wit_3.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_4 : algoveri_segmenttree_build_from_array_partial_solve_wit_4.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_5 : algoveri_segmenttree_build_from_array_partial_solve_wit_5.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_6 : algoveri_segmenttree_build_from_array_partial_solve_wit_6.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_7 : algoveri_segmenttree_build_from_array_partial_solve_wit_7.
Axiom proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_8 : algoveri_segmenttree_build_from_array_partial_solve_wit_8.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_1 : algoveri_segmenttree_query_safety_wit_1.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_2 : algoveri_segmenttree_query_safety_wit_2.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_3 : algoveri_segmenttree_query_safety_wit_3.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_4 : algoveri_segmenttree_query_safety_wit_4.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_5 : algoveri_segmenttree_query_safety_wit_5.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_6 : algoveri_segmenttree_query_safety_wit_6.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_7 : algoveri_segmenttree_query_safety_wit_7.
Axiom proof_of_algoveri_segmenttree_query_safety_wit_8 : algoveri_segmenttree_query_safety_wit_8.
Axiom proof_of_algoveri_segmenttree_query_entail_wit_1 : algoveri_segmenttree_query_entail_wit_1.
Axiom proof_of_algoveri_segmenttree_query_return_wit_1 : algoveri_segmenttree_query_return_wit_1.
Axiom proof_of_algoveri_segmenttree_query_return_wit_2 : algoveri_segmenttree_query_return_wit_2.
Axiom proof_of_algoveri_segmenttree_query_return_wit_3 : algoveri_segmenttree_query_return_wit_3.
Axiom proof_of_algoveri_segmenttree_query_return_wit_4 : algoveri_segmenttree_query_return_wit_4.
Axiom proof_of_algoveri_segmenttree_query_return_wit_5 : algoveri_segmenttree_query_return_wit_5.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_1_pure : algoveri_segmenttree_query_partial_solve_wit_1_pure.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_1 : algoveri_segmenttree_query_partial_solve_wit_1.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_2_pure : algoveri_segmenttree_query_partial_solve_wit_2_pure.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_2 : algoveri_segmenttree_query_partial_solve_wit_2.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_3_pure : algoveri_segmenttree_query_partial_solve_wit_3_pure.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_3 : algoveri_segmenttree_query_partial_solve_wit_3.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_4_pure : algoveri_segmenttree_query_partial_solve_wit_4_pure.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_4 : algoveri_segmenttree_query_partial_solve_wit_4.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_5 : algoveri_segmenttree_query_partial_solve_wit_5.
Axiom proof_of_algoveri_segmenttree_query_partial_solve_wit_6 : algoveri_segmenttree_query_partial_solve_wit_6.

End VC_Correct.
