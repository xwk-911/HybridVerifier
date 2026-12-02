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
Require Import PVbench.Projects.vst_bst_update_lookup.rocq.spec_lib.
Require Import PVbench.Projects.vst_bst_update_lookup.rocq.helper_lib.
Local Open Scope sac.

(*----- Function treebox_new -----*)

Definition treebox_new_safety_wit_1 := 
forall (retval_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_v = 0)) ,
  ((retval) # Ptr  |-> retval_v)
  **  ((( &( "b" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition treebox_new_return_wit_1 := 
(
forall (retval_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_v = 0)) ,
  ((retval) # Ptr  |-> 0)
|--
  (Box retval BEmpty )
) \/
(
forall (retval_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_v = 0)) ,
  ((retval) # Ptr  |-> 0)
|--
  (Box retval BEmpty )
).

Definition treebox_new_return_wit_1_split_goal_spatial := 
forall (retval_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_v = 0)) ,
  ((retval) # Ptr  |-> 0)
|--
  (Box retval BEmpty )
.

Definition treebox_new_partial_solve_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

(*----- Function insert -----*)

Definition insert_safety_wit_1 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus )) (PreH3 : (tree = (Plug (context) (focus)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) (PreH5 : (Ordered tree )) (PreH6 : (tree = (Plug (BTop) (tree)))) (PreH7 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre)))))) (PreH8 : (Ordered tree )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "value" ) )) # Ptr  |-> value_pre)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  (BFrame t_pre t context )
  **  (Box t focus )
  **  ((( &( "p" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition insert_safety_wit_2 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus )) (PreH3 : (tree = (Plug (context) (focus)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "value" ) )) # Ptr  |-> value_pre)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
  **  ((( &( "p" ) )) # Ptr  |-> pointer)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_3 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_key = 0)) (PreH3 : (retval_value = 0)) (PreH4 : (retval_left = 0)) (PreH5 : (retval_right = 0)) (PreH6 : (pointer = 0)) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> retval_left)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "value" ) )) # Ptr  |-> value_pre)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_safety_wit_4 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_key = 0)) (PreH3 : (retval_value = 0)) (PreH4 : (retval_left = 0)) (PreH5 : (retval_right = 0)) (PreH6 : (pointer = 0)) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "value" ) )) # Ptr  |-> value_pre)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition insert_entail_wit_1 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box t_pre tree )
|--
  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ” 
  &&  “ (Ordered tree ) ”
  &&  (BFrame t_pre t_pre BTop )
  **  (Box t_pre tree )
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box t_pre tree )
|--
  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ”
  &&  (BFrame t_pre t_pre BTop )
  **  (Box t_pre tree )
).

Definition insert_entail_wit_1_split_goal_1 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box t_pre tree )
|--
  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ”
.

Definition insert_entail_wit_1_split_goal_2 := 
forall (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box t_pre tree )
|--
  “ (tree = (Plug (BTop) (tree))) ”
.

Definition insert_entail_wit_1_split_goal_spatial := 
forall (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box t_pre tree )
|--
  (BFrame t_pre t_pre BTop )
  **  (Box t_pre tree )
.

Definition insert_entail_wit_2 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) (PreH2 : (tree = (Plug (BTop) (tree)))) (PreH3 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre)))))) (PreH4 : (Ordered tree )) ,
  (BFrame t_pre t_pre BTop )
  **  (Box t_pre tree )
|--
  EX (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ” 
  &&  “ (Ordered tree ) ”
  &&  (BFrame t_pre t_pre context )
  **  (Box t_pre focus )
.

Definition insert_entail_wit_3 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context_2: BContext) (focus_2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus_2 )) (PreH3 : (tree = (Plug (context_2) (focus_2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context_2) ((Insert (focus_2) (x_pre) (value_pre)))))) (PreH5 : (Ordered tree )) (PreH6 : (tree = (Plug (BTop) (tree)))) (PreH7 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre)))))) (PreH8 : (Ordered tree )) ,
  (BFrame t_pre t context_2 )
  **  (Box t focus_2 )
|--
  EX (pointer: Z)  (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context_2: BContext) (focus_2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus_2 )) (PreH3 : (tree = (Plug (context_2) (focus_2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context_2) ((Insert (focus_2) (x_pre) (value_pre)))))) (PreH5 : (Ordered tree )) (PreH6 : (tree = (Plug (BTop) (tree)))) (PreH7 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre)))))) (PreH8 : (Ordered tree )) ,
  (BFrame t_pre t context_2 )
  **  (Box t focus_2 )
|--
  EX (pointer: Z)  (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
).

Definition insert_entail_wit_4 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (PreH1 : (pointer <> 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
|--
  EX (rp: Z)  (lp: Z)  (k: Z)  (old_value: Z)  (lt: Tree)  (rt: Tree) ,
  “ (pointer <> 0) ” 
  &&  “ (focus = (BNode (k) (old_value) (lt) (rt))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  ((&((pointer)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((pointer)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((pointer)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((pointer)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (PreH1 : (pointer <> 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  (Heap pointer focus )
|--
  EX (rp: Z)  (lp: Z)  (k: Z)  (old_value: Z)  (lt: Tree)  (rt: Tree) ,
  “ (pointer <> 0) ” 
  &&  “ (focus = (BNode (k) (old_value) (lt) (rt))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre t context )
  **  ((&((pointer)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((pointer)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((pointer)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((pointer)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
).

Definition insert_entail_wit_5_1 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (x_pre < k)) (PreH2 : (p <> 0)) (PreH3 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH4 : (Ordered tree )) (PreH5 : (Ordered focus )) (PreH6 : (tree = (Plug (context) (focus)))) (PreH7 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((( &( "y" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre &((p)  # "tree" ->ₛ "left") context2 )
  **  (Box &((p)  # "tree" ->ₛ "left") focus2 )
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Int  |->_)
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x_pre < k)) (PreH4 : (p <> 0)) (PreH5 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH6 : (Ordered tree )) (PreH7 : (Ordered focus )) (PreH8 : (tree = (Plug (context) (focus)))) (PreH9 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre &((p)  # "tree" ->ₛ "left") context2 )
  **  (Box &((p)  # "tree" ->ₛ "left") focus2 )
).

Definition insert_entail_wit_5_2 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k < x_pre)) (PreH2 : (x_pre >= k)) (PreH3 : (p <> 0)) (PreH4 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH5 : (Ordered tree )) (PreH6 : (Ordered focus )) (PreH7 : (tree = (Plug (context) (focus)))) (PreH8 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((( &( "y" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre &((p)  # "tree" ->ₛ "right") context2 )
  **  (Box &((p)  # "tree" ->ₛ "right") focus2 )
  **  ((( &( "p" ) )) # Ptr  |->_)
  **  ((( &( "y" ) )) # Int  |->_)
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k < x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre &((p)  # "tree" ->ₛ "right") context2 )
  **  (Box &((p)  # "tree" ->ₛ "right") focus2 )
).

Definition insert_entail_wit_6 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (t: Z) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context2 )
  **  (Box t focus2 )
|--
  EX (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ” 
  &&  “ (Ordered tree ) ”
  &&  (BFrame t_pre t context )
  **  (Box t focus )
) \/
(
forall (value_pre: Z) (x_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre)))))) ,
  TT && emp 
|--
  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre))))) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ”
  &&  emp
).

Definition insert_entail_wit_6_split_goal_1 := 
forall (value_pre: Z) (x_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre)))))) ,
  ((Insert (tree) (x_pre) (value_pre)) = (Plug (BTop) ((Insert (tree) (x_pre) (value_pre)))))
.

Definition insert_entail_wit_6_split_goal_2 := 
forall (value_pre: Z) (x_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context2) ((Insert (focus2) (x_pre) (value_pre)))))) ,
  (tree = (Plug (BTop) (tree)))
.

Definition insert_return_wit_1 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k >= x_pre)) (PreH2 : (x_pre >= k)) (PreH3 : (p <> 0)) (PreH4 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH5 : (Ordered tree )) (PreH6 : (Ordered focus )) (PreH7 : (tree = (Plug (context) (focus)))) (PreH8 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
  &&  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
  &&  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
).

Definition insert_return_wit_1_split_goal_1 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
.

Definition insert_return_wit_1_split_goal_spatial := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (context: BContext) (focus: Tree) (p: Z) (t: Z) (lp: Z) (rp: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (focus = (BNode (k) (old_value) (lt) (rt)))) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
.

Definition insert_return_wit_2 := 
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_key = 0)) (PreH3 : (retval_value = 0)) (PreH4 : (retval_left = 0)) (PreH5 : (retval_right = 0)) (PreH6 : (pointer = 0)) (PreH7 : (Ordered tree )) (PreH8 : (Ordered focus )) (PreH9 : (tree = (Plug (context) (focus)))) (PreH10 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> retval)
  **  (Heap pointer focus )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
  &&  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
) \/
(
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (x_pre <= INT_MAX)) (PreH2 : (x_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_key = 0)) (PreH5 : (retval_value = 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (pointer = 0)) (PreH9 : (Ordered tree )) (PreH10 : (Ordered focus )) (PreH11 : (tree = (Plug (context) (focus)))) (PreH12 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> retval)
  **  (Heap pointer focus )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
  &&  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
).

Definition insert_return_wit_2_split_goal_1 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (x_pre <= INT_MAX)) (PreH2 : (x_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_key = 0)) (PreH5 : (retval_value = 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (pointer = 0)) (PreH9 : (Ordered tree )) (PreH10 : (Ordered focus )) (PreH11 : (tree = (Plug (context) (focus)))) (PreH12 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> retval)
  **  (Heap pointer focus )
|--
  “ (Ordered (Insert (tree) (x_pre) (value_pre)) ) ”
.

Definition insert_return_wit_2_split_goal_spatial := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (retval_right: Z) (retval_left: Z) (retval_value: Z) (retval_key: Z) (retval: Z) (PreH1 : (x_pre <= INT_MAX)) (PreH2 : (x_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_key = 0)) (PreH5 : (retval_value = 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (pointer = 0)) (PreH9 : (Ordered tree )) (PreH10 : (Ordered focus )) (PreH11 : (tree = (Plug (context) (focus)))) (PreH12 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  ((&((retval)  # "tree" ->ₛ "key")) # Int  |-> x_pre)
  **  ((&((retval)  # "tree" ->ₛ "value")) # Ptr  |-> value_pre)
  **  ((&((retval)  # "tree" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "tree" ->ₛ "right")) # Ptr  |-> 0)
  **  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> retval)
  **  (Heap pointer focus )
|--
  (Box t_pre (Insert (tree) (x_pre) (value_pre)) )
.

Definition insert_partial_solve_wit_1 := 
forall (value_pre: Z) (x_pre: Z) (t_pre: Z) (tree: Tree) (t: Z) (context: BContext) (focus: Tree) (pointer: Z) (PreH1 : (pointer = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre)))))) ,
  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
|--
  “ (pointer = 0) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Insert (tree) (x_pre) (value_pre)) = (Plug (context) ((Insert (focus) (x_pre) (value_pre))))) ”
  &&  (BFrame t_pre t context )
  **  ((t) # Ptr  |-> pointer)
  **  (Heap pointer focus )
.

(*----- Function lookup -----*)

Definition lookup_safety_wit_1 := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus )) (PreH3 : (tree = (Plug (context) (focus)))) (PreH4 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH5 : (Ordered tree )) (PreH6 : (tree = (Plug (BTop) (tree)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (BFrame b_pre cursor context )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
  **  ((( &( "v" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lookup_safety_wit_2 := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (p = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  (BFrame b_pre cursor context )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
  **  ((( &( "v" ) )) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lookup_entail_wit_1 := 
(
forall (b_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box b_pre tree )
|--
  EX (root: Z) ,
  “ (Ordered tree ) ”
  &&  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
) \/
(
forall (b_pre: Z) (tree: Tree) (PreH1 : (Ordered tree )) ,
  (Box b_pre tree )
|--
  EX (root: Z) ,
  “ (Ordered tree ) ”
  &&  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
).

Definition lookup_entail_wit_2 := 
(
forall (b_pre: Z) (tree: Tree) (root: Z) (PreH1 : (Ordered tree )) ,
  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
|--
  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ”
  &&  (BFrame b_pre b_pre BTop )
  **  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
) \/
(
forall (b_pre: Z) (tree: Tree) (root: Z) (PreH1 : (Ordered tree )) ,
  (Heap root tree )
|--
  “ (tree = (Plug (BTop) (tree))) ”
  &&  (BFrame b_pre b_pre BTop )
  **  (Heap root tree )
).

Definition lookup_entail_wit_2_split_goal_1 := 
forall (tree: Tree) (root: Z) (PreH1 : (Ordered tree )) ,
  (Heap root tree )
|--
  “ (tree = (Plug (BTop) (tree))) ”
.

Definition lookup_entail_wit_2_split_goal_spatial := 
forall (b_pre: Z) (tree: Tree) (root: Z) (PreH1 : (Ordered tree )) ,
  (Heap root tree )
|--
  (BFrame b_pre b_pre BTop )
  **  (Heap root tree )
.

Definition lookup_entail_wit_3 := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (PreH1 : (Ordered tree )) (PreH2 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre b_pre BTop )
  **  ((b_pre) # Ptr  |-> p)
  **  (Heap p tree )
|--
  EX (cursor: Z)  (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ”
  &&  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
.

Definition lookup_entail_wit_4 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor_2: Z) (context_2: BContext) (focus: Tree) (PreH1 : (p <> 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context_2) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor_2 context_2 )
  **  ((cursor_2) # Ptr  |-> p)
  **  (Heap p focus )
|--
  EX (rp: Z)  (lp: Z)  (cursor: Z)  (context: BContext)  (k: Z)  (old_value: Z)  (lt: Tree)  (rt: Tree) ,
  “ (p <> 0) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (Ordered (BNode (k) (old_value) (lt) (rt)) ) ” 
  &&  “ (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt))))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre))) ”
  &&  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
) \/
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor_2: Z) (context_2: BContext) (focus: Tree) (PreH1 : (p <> 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context_2) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor_2 context_2 )
  **  ((cursor_2) # Ptr  |-> p)
  **  (Heap p focus )
|--
  EX (rp: Z)  (lp: Z)  (cursor: Z)  (context: BContext)  (k: Z)  (old_value: Z)  (lt: Tree)  (rt: Tree) ,
  “ (p <> 0) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (Ordered (BNode (k) (old_value) (lt) (rt)) ) ” 
  &&  “ (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt))))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre))) ”
  &&  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
).

Definition lookup_entail_wit_5_1 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (x_pre < k)) (PreH2 : (p <> 0)) (PreH3 : (Ordered tree )) (PreH4 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH5 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH6 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  ((( &( "y" ) )) # Int  |-> k)
  **  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (cursor2: Z)  (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre))) ”
  &&  (BFrame b_pre cursor2 context2 )
  **  ((cursor2) # Ptr  |-> lp)
  **  (Heap lp focus2 )
  **  ((( &( "y" ) )) # Int  |->_)
) \/
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (x_pre < k)) (PreH4 : (p <> 0)) (PreH5 : (Ordered tree )) (PreH6 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH7 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH8 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (cursor2: Z)  (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre))) ”
  &&  (BFrame b_pre cursor2 context2 )
  **  ((cursor2) # Ptr  |-> lp)
  **  (Heap lp focus2 )
).

Definition lookup_entail_wit_5_2 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k < x_pre)) (PreH2 : (x_pre >= k)) (PreH3 : (p <> 0)) (PreH4 : (Ordered tree )) (PreH5 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH6 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH7 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  ((( &( "y" ) )) # Int  |-> k)
  **  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (cursor2: Z)  (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre))) ”
  &&  (BFrame b_pre cursor2 context2 )
  **  ((cursor2) # Ptr  |-> rp)
  **  (Heap rp focus2 )
  **  ((( &( "y" ) )) # Int  |->_)
) \/
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k < x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (Ordered tree )) (PreH7 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH8 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH9 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  EX (cursor2: Z)  (context2: BContext)  (focus2: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus2 ) ” 
  &&  “ (tree = (Plug (context2) (focus2))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre))) ”
  &&  (BFrame b_pre cursor2 context2 )
  **  ((cursor2) # Ptr  |-> rp)
  **  (Heap rp focus2 )
).

Definition lookup_entail_wit_6 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (cursor2: Z) (p: Z) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre)))) ,
  (BFrame b_pre cursor2 context2 )
  **  ((cursor2) # Ptr  |-> p)
  **  (Heap p focus2 )
|--
  EX (cursor: Z)  (context: BContext)  (focus: Tree) ,
  “ (Ordered tree ) ” 
  &&  “ (Ordered focus ) ” 
  &&  “ (tree = (Plug (context) (focus))) ” 
  &&  “ ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre))) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (tree = (Plug (BTop) (tree))) ”
  &&  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
) \/
(
forall (x_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre)))) ,
  TT && emp 
|--
  “ (tree = (Plug (BTop) (tree))) ”
  &&  emp
).

Definition lookup_entail_wit_6_split_goal_1 := 
forall (x_pre: Z) (tree: Tree) (context2: BContext) (focus2: Tree) (PreH1 : (Ordered tree )) (PreH2 : (Ordered focus2 )) (PreH3 : (tree = (Plug (context2) (focus2)))) (PreH4 : ((Lookup (tree) (x_pre)) = (Lookup (focus2) (x_pre)))) ,
  (tree = (Plug (BTop) (tree)))
.

Definition lookup_return_wit_1 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (p = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
|--
  “ (0 = (Lookup (tree) (x_pre))) ”
  &&  (Box b_pre tree )
) \/
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (p = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
|--
  “ (0 = (Lookup (tree) (x_pre))) ”
  &&  (Box b_pre tree )
).

Definition lookup_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (p = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
|--
  “ (0 = (Lookup (tree) (x_pre))) ”
.

Definition lookup_return_wit_1_split_goal_spatial := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (cursor: Z) (context: BContext) (focus: Tree) (PreH1 : (p = 0)) (PreH2 : (Ordered tree )) (PreH3 : (Ordered focus )) (PreH4 : (tree = (Plug (context) (focus)))) (PreH5 : ((Lookup (tree) (x_pre)) = (Lookup (focus) (x_pre)))) (PreH6 : (Ordered tree )) (PreH7 : (tree = (Plug (BTop) (tree)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  (Heap p focus )
|--
  (Box b_pre tree )
.

Definition lookup_return_wit_2 := 
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k >= x_pre)) (PreH2 : (x_pre >= k)) (PreH3 : (p <> 0)) (PreH4 : (Ordered tree )) (PreH5 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH6 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH7 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (old_value = (Lookup (tree) (x_pre))) ”
  &&  (Box b_pre tree )
) \/
(
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (Ordered tree )) (PreH7 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH8 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH9 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (old_value = (Lookup (tree) (x_pre))) ”
  &&  (Box b_pre tree )
).

Definition lookup_return_wit_2_split_goal_1 := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (Ordered tree )) (PreH7 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH8 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH9 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (old_value = (Lookup (tree) (x_pre))) ”
.

Definition lookup_return_wit_2_split_goal_spatial := 
forall (x_pre: Z) (b_pre: Z) (tree: Tree) (p: Z) (context: BContext) (cursor: Z) (k: Z) (old_value: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (k >= INT_MIN)) (PreH3 : (k >= x_pre)) (PreH4 : (x_pre >= k)) (PreH5 : (p <> 0)) (PreH6 : (Ordered tree )) (PreH7 : (Ordered (BNode (k) (old_value) (lt) (rt)) )) (PreH8 : (tree = (Plug (context) ((BNode (k) (old_value) (lt) (rt)))))) (PreH9 : ((Lookup (tree) (x_pre)) = (Lookup ((BNode (k) (old_value) (lt) (rt))) (x_pre)))) ,
  (BFrame b_pre cursor context )
  **  ((cursor) # Ptr  |-> p)
  **  ((&((p)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p)  # "tree" ->ₛ "value")) # Ptr  |-> old_value)
  **  ((&((p)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  (Box b_pre tree )
.

(*----- Function tree_free -----*)

Definition tree_free_safety_wit_1 := 
forall (p_pre: Z) (tree: Tree) ,
  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  (Heap p_pre tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition tree_free_entail_wit_1 := 
(
forall (p_pre: Z) (tree: Tree) (PreH1 : (p_pre <> 0)) ,
  (Heap p_pre tree )
|--
  EX (rp: Z)  (lp: Z)  (k: Z)  (v: Z)  (lt: Tree)  (rt: Tree) ,
  “ (p_pre <> 0) ” 
  &&  “ (tree = (BNode (k) (v) (lt) (rt))) ”
  &&  ((&((p_pre)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p_pre)  # "tree" ->ₛ "value")) # Ptr  |-> v)
  **  ((&((p_pre)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p_pre)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
) \/
(
forall (p_pre: Z) (tree: Tree) (PreH1 : (p_pre <> 0)) ,
  (Heap p_pre tree )
|--
  EX (rp: Z)  (lp: Z)  (k: Z)  (v: Z)  (lt: Tree)  (rt: Tree) ,
  “ (p_pre <> 0) ” 
  &&  “ (tree = (BNode (k) (v) (lt) (rt))) ”
  &&  ((&((p_pre)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p_pre)  # "tree" ->ₛ "value")) # Ptr  |-> v)
  **  ((&((p_pre)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p_pre)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
).

Definition tree_free_return_wit_1 := 
forall (p_pre: Z) (tree: Tree) (k: Z) (v: Z) (lt: Tree) (rt: Tree) (PreH1 : (p_pre <> 0)) (PreH2 : (tree = (BNode (k) (v) (lt) (rt)))) ,
  TT && emp 
|--
  TT && emp 
.

Definition tree_free_return_wit_2 := 
(
forall (p_pre: Z) (tree: Tree) (PreH1 : (p_pre = 0)) ,
  (Heap p_pre tree )
|--
  TT && emp 
) \/
(
forall (p_pre: Z) (tree: Tree) (PreH1 : (p_pre = 0)) ,
  (Heap p_pre tree )
|--
  TT && emp 
).

Definition tree_free_return_wit_2_split_goal_spatial := 
forall (p_pre: Z) (tree: Tree) (PreH1 : (p_pre = 0)) ,
  (Heap p_pre tree )
|--
  TT && emp 
.

Definition tree_free_partial_solve_wit_1 := 
forall (p_pre: Z) (tree: Tree) (k: Z) (v: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (p_pre <> 0)) (PreH2 : (tree = (BNode (k) (v) (lt) (rt)))) ,
  ((&((p_pre)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p_pre)  # "tree" ->ₛ "value")) # Ptr  |-> v)
  **  ((&((p_pre)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p_pre)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (p_pre <> 0) ” 
  &&  “ (tree = (BNode (k) (v) (lt) (rt))) ”
  &&  ((&((p_pre)  # "tree" ->ₛ "key")) # Int  |-> k)
  **  ((&((p_pre)  # "tree" ->ₛ "value")) # Ptr  |-> v)
  **  ((&((p_pre)  # "tree" ->ₛ "left")) # Ptr  |-> lp)
  **  ((&((p_pre)  # "tree" ->ₛ "right")) # Ptr  |-> rp)
  **  (Heap lp lt )
  **  (Heap rp rt )
.

Definition tree_free_partial_solve_wit_2 := 
forall (p_pre: Z) (tree: Tree) (k: Z) (v: Z) (lt: Tree) (rt: Tree) (lp: Z) (rp: Z) (PreH1 : (p_pre <> 0)) (PreH2 : (tree = (BNode (k) (v) (lt) (rt)))) ,
  (Heap lp lt )
  **  (Heap rp rt )
|--
  “ (p_pre <> 0) ” 
  &&  “ (tree = (BNode (k) (v) (lt) (rt))) ”
  &&  (Heap lp lt )
  **  (Heap rp rt )
.

Definition tree_free_partial_solve_wit_3 := 
forall (p_pre: Z) (tree: Tree) (k: Z) (v: Z) (lt: Tree) (rt: Tree) (rp: Z) (PreH1 : (p_pre <> 0)) (PreH2 : (tree = (BNode (k) (v) (lt) (rt)))) ,
  (Heap rp rt )
|--
  “ (p_pre <> 0) ” 
  &&  “ (tree = (BNode (k) (v) (lt) (rt))) ”
  &&  (Heap rp rt )
.

(*----- Function treebox_free -----*)

Definition treebox_free_entail_wit_1 := 
(
forall (b_pre: Z) (tree: Tree) ,
  (Box b_pre tree )
|--
  EX (root: Z) ,
  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
) \/
(
forall (b_pre: Z) (tree: Tree) ,
  (Box b_pre tree )
|--
  EX (root: Z) ,
  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
).

Definition treebox_free_return_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

Definition treebox_free_partial_solve_wit_1 := 
forall (b_pre: Z) (tree: Tree) (root: Z) ,
  ((b_pre) # Ptr  |-> root)
  **  (Heap root tree )
|--
  (Heap root tree )
  **  ((b_pre) # Ptr  |-> root)
.

Definition treebox_free_partial_solve_wit_2 := 
forall (b_pre: Z) (root: Z) ,
  ((b_pre) # Ptr  |-> root)
|--
  ((b_pre) # Ptr  |-> root)
.

(*----- Function bst_build -----*)

Definition bst_build_safety_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Box b_pre BEmpty )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bst_build_safety_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i))) ((Znth i xs 0)) ((Znth i vs 0))) )) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i_2 = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i))) ((Znth i xs 0)) ((Znth i vs 0))) )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition bst_build_entail_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  (Box b_pre BEmpty )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (0)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (0)) (sublist (0) (0) (xs)) (sublist (0) (0) (vs)) ) ”
  &&  (Box b_pre (Built (xs) (vs) (0)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
) \/
(
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  (Box b_pre BEmpty )
|--
  “ (MapMatches (Built (xs) (vs) (0)) (sublist (0) (0) (xs)) (sublist (0) (0) (vs)) ) ” 
  &&  “ (Ordered (Built (xs) (vs) (0)) ) ”
  &&  (Box b_pre (Built (xs) (vs) (0)) )
).

Definition bst_build_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  (Box b_pre BEmpty )
|--
  “ (MapMatches (Built (xs) (vs) (0)) (sublist (0) (0) (xs)) (sublist (0) (0) (vs)) ) ”
.

Definition bst_build_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  (Box b_pre BEmpty )
|--
  “ (Ordered (Built (xs) (vs) (0)) ) ”
.

Definition bst_build_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) ,
  (Box b_pre BEmpty )
|--
  (Box b_pre (Built (xs) (vs) (0)) )
.

Definition bst_build_entail_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (vs)) = n_pre)) (PreH5 : (i = 0)) (PreH6 : (Ordered (Built (xs) (vs) (i)) )) (PreH7 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ”
  &&  (Box b_pre (Built (xs) (vs) (i)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
.

Definition bst_build_entail_wit_3 := 
(
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )) (PreH2 : (i_2 < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) ((i_2 + 1 ))) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) ((i_2 + 1 ))) (sublist (0) ((i_2 + 1 )) (xs)) (sublist (0) ((i_2 + 1 )) (vs)) ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ”
  &&  (Box b_pre (Built (xs) (vs) ((i_2 + 1 ))) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
) \/
(
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )) (PreH2 : (i_2 < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )
|--
  “ (MapMatches (Built (xs) (vs) ((i_2 + 1 ))) (sublist (0) ((i_2 + 1 )) (xs)) (sublist (0) ((i_2 + 1 )) (vs)) ) ” 
  &&  “ (Ordered (Built (xs) (vs) ((i_2 + 1 ))) ) ”
  &&  (Box b_pre (Built (xs) (vs) ((i_2 + 1 ))) )
).

Definition bst_build_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )) (PreH2 : (i_2 < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )
|--
  “ (MapMatches (Built (xs) (vs) ((i_2 + 1 ))) (sublist (0) ((i_2 + 1 )) (xs)) (sublist (0) ((i_2 + 1 )) (vs)) ) ”
.

Definition bst_build_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )) (PreH2 : (i_2 < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )
|--
  “ (Ordered (Built (xs) (vs) ((i_2 + 1 ))) ) ”
.

Definition bst_build_entail_wit_3_split_goal_spatial := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (Ordered (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )) (PreH2 : (i_2 < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH10 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (vs)) = n_pre)) (PreH15 : (i = 0)) (PreH16 : (Ordered (Built (xs) (vs) (i)) )) (PreH17 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Insert ((Built (xs) (vs) (i_2))) ((Znth i_2 xs 0)) ((Znth i_2 vs 0))) )
|--
  (Box b_pre (Built (xs) (vs) ((i_2 + 1 ))) )
.

Definition bst_build_return_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (Ordered (Built (xs) (vs) (n_pre)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (n_pre)) xs vs ) ”
  &&  (Box b_pre (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
) \/
(
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
|--
  “ (MapMatches (Built (xs) (vs) (n_pre)) xs vs ) ” 
  &&  “ (Ordered (Built (xs) (vs) (n_pre)) ) ”
  &&  (Box b_pre (Built (xs) (vs) (n_pre)) )
).

Definition bst_build_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
|--
  “ (MapMatches (Built (xs) (vs) (n_pre)) xs vs ) ”
.

Definition bst_build_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
|--
  “ (Ordered (Built (xs) (vs) (n_pre)) ) ”
.

Definition bst_build_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
|--
  (Box b_pre (Built (xs) (vs) (n_pre)) )
.

Definition bst_build_partial_solve_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (Box b_pre (Built (xs) (vs) (i_2)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) (i_2)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ”
  &&  (((keys_pre + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 xs 0))
  **  (IntArray.missing_i keys_pre i_2 0 n_pre xs )
  **  (Box b_pre (Built (xs) (vs) (i_2)) )
  **  (PtrArray.full values_pre n_pre vs )
.

Definition bst_build_partial_solve_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i_2)) (PreH7 : (i_2 <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) ,
  (IntArray.full keys_pre n_pre xs )
  **  (Box b_pre (Built (xs) (vs) (i_2)) )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) (i_2)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ”
  &&  (((values_pre + (i_2 * sizeof(PTR)))) # Ptr  |-> (Znth i_2 vs 0))
  **  (PtrArray.missing_i values_pre i_2 0 n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
  **  (Box b_pre (Built (xs) (vs) (i_2)) )
.

Definition bst_build_partial_solve_wit_3_pure := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i_2 = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) ,
  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Box b_pre (Built (xs) (vs) (i)) )
|--
  “ (Ordered (Built (xs) (vs) (i)) ) ”
.

Definition bst_build_partial_solve_wit_3_aux := 
forall (n_pre: Z) (values_pre: Z) (keys_pre: Z) (b_pre: Z) (vs: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (vs)) = n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= n_pre)) (PreH8 : (Ordered (Built (xs) (vs) (i)) )) (PreH9 : (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) )) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 10000)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (vs)) = n_pre)) (PreH14 : (i_2 = 0)) (PreH15 : (Ordered (Built (xs) (vs) (i_2)) )) (PreH16 : (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) )) ,
  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
  **  (Box b_pre (Built (xs) (vs) (i)) )
|--
  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) (i)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i)) (sublist (0) (i) (xs)) (sublist (0) (i) (vs)) ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (i_2 = 0) ” 
  &&  “ (Ordered (Built (xs) (vs) (i_2)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (i_2)) (sublist (0) (i_2) (xs)) (sublist (0) (i_2) (vs)) ) ”
  &&  (Box b_pre (Built (xs) (vs) (i)) )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full keys_pre n_pre xs )
.

Definition bst_build_partial_solve_wit_3 := bst_build_partial_solve_wit_3_pure -> bst_build_partial_solve_wit_3_aux.

(*----- Function bst_query -----*)

Definition bst_query_safety_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (PreH1 : (Ordered tree )) (PreH2 : (0 <= m_pre)) (PreH3 : (m_pre <= 10000)) (PreH4 : ((Zlength (qs)) = m_pre)) (PreH5 : ((Zlength (old)) = m_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "queries" ) )) # Ptr  |-> queries_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition bst_query_safety_wit_2 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Lookup (tree) ((Znth i qs 0))))) (PreH2 : (i < m_pre)) (PreH3 : (Ordered tree )) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (qs)) = m_pre)) (PreH7 : ((Zlength (old)) = m_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= m_pre)) (PreH10 : (Ordered tree )) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= 10000)) (PreH13 : ((Zlength (qs)) = m_pre)) (PreH14 : ((Zlength (old)) = m_pre)) ,
  (PtrArray.full out_pre m_pre (replace_Znth (i) (retval) ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))))) )
  **  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "queries" ) )) # Ptr  |-> queries_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition bst_query_entail_wit_1 := 
(
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (PreH1 : (Ordered tree )) (PreH2 : (0 <= m_pre)) (PreH3 : (m_pre <= 10000)) (PreH4 : ((Zlength (qs)) = m_pre)) (PreH5 : ((Zlength (old)) = m_pre)) ,
  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (0) (qs))))) ((sublist (0) (m_pre) (old)))) )
) \/
(
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (PreH1 : (Ordered tree )) (PreH2 : (0 <= m_pre)) (PreH3 : (m_pre <= 10000)) (PreH4 : ((Zlength (qs)) = m_pre)) (PreH5 : ((Zlength (old)) = m_pre)) ,
  TT && emp 
|--
  “ (old = (app ((Answers (tree) ((sublist (0) (0) (qs))))) ((sublist (0) (m_pre) (old))))) ”
  &&  emp
).

Definition bst_query_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (PreH1 : (Ordered tree )) (PreH2 : (0 <= m_pre)) (PreH3 : (m_pre <= 10000)) (PreH4 : ((Zlength (qs)) = m_pre)) (PreH5 : ((Zlength (old)) = m_pre)) ,
  (old = (app ((Answers (tree) ((sublist (0) (0) (qs))))) ((sublist (0) (m_pre) (old)))))
.

Definition bst_query_entail_wit_2 := 
(
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Lookup (tree) ((Znth i qs 0))))) (PreH2 : (i < m_pre)) (PreH3 : (Ordered tree )) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (qs)) = m_pre)) (PreH7 : ((Zlength (old)) = m_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= m_pre)) (PreH10 : (Ordered tree )) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= 10000)) (PreH13 : ((Zlength (qs)) = m_pre)) (PreH14 : ((Zlength (old)) = m_pre)) ,
  (PtrArray.full out_pre m_pre (replace_Znth (i) (retval) ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))))) )
  **  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
|--
  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) ((i + 1 )) (qs))))) ((sublist ((i + 1 )) (m_pre) (old)))) )
) \/
(
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Lookup (tree) ((Znth i qs 0))))) (PreH2 : (i < m_pre)) (PreH3 : (Ordered tree )) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (qs)) = m_pre)) (PreH7 : ((Zlength (old)) = m_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= m_pre)) (PreH10 : (Ordered tree )) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= 10000)) (PreH13 : ((Zlength (qs)) = m_pre)) (PreH14 : ((Zlength (old)) = m_pre)) ,
  TT && emp 
|--
  “ ((replace_Znth (i) (retval) ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))))) = (app ((Answers (tree) ((sublist (0) ((i + 1 )) (qs))))) ((sublist ((i + 1 )) (m_pre) (old))))) ”
  &&  emp
).

Definition bst_query_entail_wit_2_split_goal_1 := 
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Lookup (tree) ((Znth i qs 0))))) (PreH2 : (i < m_pre)) (PreH3 : (Ordered tree )) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (qs)) = m_pre)) (PreH7 : ((Zlength (old)) = m_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= m_pre)) (PreH10 : (Ordered tree )) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= 10000)) (PreH13 : ((Zlength (qs)) = m_pre)) (PreH14 : ((Zlength (old)) = m_pre)) ,
  ((replace_Znth (i) (retval) ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))))) = (app ((Answers (tree) ((sublist (0) ((i + 1 )) (qs))))) ((sublist ((i + 1 )) (m_pre) (old)))))
.

Definition bst_query_return_wit_1 := 
(
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
|--
  “ (i = m_pre) ”
  &&  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Answers (tree) (qs)) )
) \/
(
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  TT && emp 
|--
  “ ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) = (Answers (tree) (qs))) ”
  &&  emp
).

Definition bst_query_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i >= m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  ((app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) = (Answers (tree) (qs)))
.

Definition bst_query_partial_solve_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i < m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
|--
  “ (i < m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (((queries_pre + (i * sizeof(INT)))) # Int  |-> (Znth i qs 0))
  **  (IntArray.missing_i queries_pre i 0 m_pre qs )
  **  (Box b_pre tree )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
.

Definition bst_query_partial_solve_wit_2_pure := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i < m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  (IntArray.full queries_pre m_pre qs )
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "queries" ) )) # Ptr  |-> queries_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Box b_pre tree )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
|--
  “ (Ordered tree ) ”
.

Definition bst_query_partial_solve_wit_2_aux := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (PreH1 : (i < m_pre)) (PreH2 : (Ordered tree )) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (qs)) = m_pre)) (PreH6 : ((Zlength (old)) = m_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= m_pre)) (PreH9 : (Ordered tree )) (PreH10 : (0 <= m_pre)) (PreH11 : (m_pre <= 10000)) (PreH12 : ((Zlength (qs)) = m_pre)) (PreH13 : ((Zlength (old)) = m_pre)) ,
  (IntArray.full queries_pre m_pre qs )
  **  (Box b_pre tree )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
|--
  “ (Ordered tree ) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
.

Definition bst_query_partial_solve_wit_2 := bst_query_partial_solve_wit_2_pure -> bst_query_partial_solve_wit_2_aux.

Definition bst_query_partial_solve_wit_3 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (b_pre: Z) (old: (@list Z)) (qs: (@list Z)) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Lookup (tree) ((Znth i qs 0))))) (PreH2 : (i < m_pre)) (PreH3 : (Ordered tree )) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (qs)) = m_pre)) (PreH7 : ((Zlength (old)) = m_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= m_pre)) (PreH10 : (Ordered tree )) (PreH11 : (0 <= m_pre)) (PreH12 : (m_pre <= 10000)) (PreH13 : ((Zlength (qs)) = m_pre)) (PreH14 : ((Zlength (old)) = m_pre)) ,
  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
|--
  “ (retval = (Lookup (tree) ((Znth i qs 0)))) ” 
  &&  “ (i < m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= m_pre) ” 
  &&  “ (Ordered tree ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (((out_pre + (i * sizeof(PTR)))) # Ptr  |->_)
  **  (PtrArray.missing_i out_pre i 0 m_pre (app ((Answers (tree) ((sublist (0) (i) (qs))))) ((sublist (i) (m_pre) (old)))) )
  **  (Box b_pre tree )
  **  (IntArray.full queries_pre m_pre qs )
.

(*----- Function bst_update_lookup_client -----*)

Definition bst_update_lookup_client_entail_wit_1 := 
(
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = m_pre)) (PreH2 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH3 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= 10000)) (PreH8 : ((Zlength (xs)) = n_pre)) (PreH9 : ((Zlength (vs)) = n_pre)) (PreH10 : ((Zlength (qs)) = m_pre)) (PreH11 : ((Zlength (old)) = m_pre)) ,
  (Box retval (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Answers ((Built (xs) (vs) (n_pre))) (qs)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
|--
  “ (retval_2 = m_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs))) ”
  &&  (Box retval (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Expected (xs) (vs) (qs)) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = m_pre)) (PreH2 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH3 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= 10000)) (PreH8 : ((Zlength (xs)) = n_pre)) (PreH9 : ((Zlength (vs)) = n_pre)) (PreH10 : ((Zlength (qs)) = m_pre)) (PreH11 : ((Zlength (old)) = m_pre)) ,
  TT && emp 
|--
  “ ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs))) ” 
  &&  “ ((Answers ((Built (xs) (vs) (n_pre))) (qs)) = (Expected (xs) (vs) (qs))) ”
  &&  emp
).

Definition bst_update_lookup_client_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = m_pre)) (PreH2 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH3 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= 10000)) (PreH8 : ((Zlength (xs)) = n_pre)) (PreH9 : ((Zlength (vs)) = n_pre)) (PreH10 : ((Zlength (qs)) = m_pre)) (PreH11 : ((Zlength (old)) = m_pre)) ,
  ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs)))
.

Definition bst_update_lookup_client_entail_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval_2: Z) (PreH1 : (retval_2 = m_pre)) (PreH2 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH3 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (0 <= m_pre)) (PreH7 : (m_pre <= 10000)) (PreH8 : ((Zlength (xs)) = n_pre)) (PreH9 : ((Zlength (vs)) = n_pre)) (PreH10 : ((Zlength (qs)) = m_pre)) (PreH11 : ((Zlength (old)) = m_pre)) ,
  ((Answers ((Built (xs) (vs) (n_pre))) (qs)) = (Expected (xs) (vs) (qs)))
.

Definition bst_update_lookup_client_return_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (count: Z) (PreH1 : (count = m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (vs)) = n_pre)) (PreH8 : ((Zlength (qs)) = m_pre)) (PreH9 : ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs)))) ,
  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Expected (xs) (vs) (qs)) )
|--
  “ (count = m_pre) ”
  &&  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Expected (xs) (vs) (qs)) )
.

Definition bst_update_lookup_client_partial_solve_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : ((Zlength (qs)) = m_pre)) (PreH8 : ((Zlength (old)) = m_pre)) ,
  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
.

Definition bst_update_lookup_client_partial_solve_wit_2_pure := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : ((Zlength (qs)) = m_pre)) (PreH8 : ((Zlength (old)) = m_pre)) ,
  (Box retval BEmpty )
  **  ((( &( "b" ) )) # Ptr  |-> retval)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "queries" ) )) # Ptr  |-> queries_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ”
.

Definition bst_update_lookup_client_partial_solve_wit_2_aux := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= m_pre)) (PreH4 : (m_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (vs)) = n_pre)) (PreH7 : ((Zlength (qs)) = m_pre)) (PreH8 : ((Zlength (old)) = m_pre)) ,
  (Box retval BEmpty )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (Box retval BEmpty )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
.

Definition bst_update_lookup_client_partial_solve_wit_2 := bst_update_lookup_client_partial_solve_wit_2_pure -> bst_update_lookup_client_partial_solve_wit_2_aux.

Definition bst_update_lookup_client_partial_solve_wit_3_pure := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH2 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= 10000)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (vs)) = n_pre)) (PreH9 : ((Zlength (qs)) = m_pre)) (PreH10 : ((Zlength (old)) = m_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (Box retval (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  ((( &( "b" ) )) # Ptr  |-> retval)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "queries" ) )) # Ptr  |-> queries_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (Ordered (Built (xs) (vs) (n_pre)) ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
.

Definition bst_update_lookup_client_partial_solve_wit_3_aux := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (old: (@list Z)) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (Ordered (Built (xs) (vs) (n_pre)) )) (PreH2 : (MapMatches (Built (xs) (vs) (n_pre)) xs vs )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= m_pre)) (PreH6 : (m_pre <= 10000)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (vs)) = n_pre)) (PreH9 : ((Zlength (qs)) = m_pre)) (PreH10 : ((Zlength (old)) = m_pre)) ,
  (Box retval (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
|--
  “ (Ordered (Built (xs) (vs) (n_pre)) ) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ” 
  &&  “ (Ordered (Built (xs) (vs) (n_pre)) ) ” 
  &&  “ (MapMatches (Built (xs) (vs) (n_pre)) xs vs ) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Zlength (old)) = m_pre) ”
  &&  (Box retval (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre old )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
.

Definition bst_update_lookup_client_partial_solve_wit_3 := bst_update_lookup_client_partial_solve_wit_3_pure -> bst_update_lookup_client_partial_solve_wit_3_aux.

Definition bst_update_lookup_client_partial_solve_wit_4 := 
forall (out_pre: Z) (m_pre: Z) (queries_pre: Z) (n_pre: Z) (values_pre: Z) (keys_pre: Z) (qs: (@list Z)) (vs: (@list Z)) (xs: (@list Z)) (count: Z) (b: Z) (PreH1 : (count = m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= m_pre)) (PreH5 : (m_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (vs)) = n_pre)) (PreH8 : ((Zlength (qs)) = m_pre)) (PreH9 : ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs)))) ,
  (Box b (Built (xs) (vs) (n_pre)) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Expected (xs) (vs) (qs)) )
|--
  “ (count = m_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (vs)) = n_pre) ” 
  &&  “ ((Zlength (qs)) = m_pre) ” 
  &&  “ ((Expected (xs) (vs) (qs)) = (Answers ((Built (xs) (vs) (n_pre))) (qs))) ”
  &&  (Box b (Built (xs) (vs) ((Zlength (xs)))) )
  **  (IntArray.full keys_pre n_pre xs )
  **  (PtrArray.full values_pre n_pre vs )
  **  (IntArray.full queries_pre m_pre qs )
  **  (PtrArray.full out_pre m_pre (Expected (xs) (vs) (qs)) )
.

Module Type VC_Correct.


Axiom proof_of_treebox_new_safety_wit_1 : treebox_new_safety_wit_1.
Axiom proof_of_treebox_new_return_wit_1 : treebox_new_return_wit_1.
Axiom proof_of_treebox_new_partial_solve_wit_1 : treebox_new_partial_solve_wit_1.
Axiom proof_of_insert_safety_wit_1 : insert_safety_wit_1.
Axiom proof_of_insert_safety_wit_2 : insert_safety_wit_2.
Axiom proof_of_insert_safety_wit_3 : insert_safety_wit_3.
Axiom proof_of_insert_safety_wit_4 : insert_safety_wit_4.
Axiom proof_of_insert_entail_wit_1 : insert_entail_wit_1.
Axiom proof_of_insert_entail_wit_2 : insert_entail_wit_2.
Axiom proof_of_insert_entail_wit_3 : insert_entail_wit_3.
Axiom proof_of_insert_entail_wit_4 : insert_entail_wit_4.
Axiom proof_of_insert_entail_wit_5_1 : insert_entail_wit_5_1.
Axiom proof_of_insert_entail_wit_5_2 : insert_entail_wit_5_2.
Axiom proof_of_insert_entail_wit_6 : insert_entail_wit_6.
Axiom proof_of_insert_return_wit_1 : insert_return_wit_1.
Axiom proof_of_insert_return_wit_2 : insert_return_wit_2.
Axiom proof_of_insert_partial_solve_wit_1 : insert_partial_solve_wit_1.
Axiom proof_of_lookup_safety_wit_1 : lookup_safety_wit_1.
Axiom proof_of_lookup_safety_wit_2 : lookup_safety_wit_2.
Axiom proof_of_lookup_entail_wit_1 : lookup_entail_wit_1.
Axiom proof_of_lookup_entail_wit_2 : lookup_entail_wit_2.
Axiom proof_of_lookup_entail_wit_3 : lookup_entail_wit_3.
Axiom proof_of_lookup_entail_wit_4 : lookup_entail_wit_4.
Axiom proof_of_lookup_entail_wit_5_1 : lookup_entail_wit_5_1.
Axiom proof_of_lookup_entail_wit_5_2 : lookup_entail_wit_5_2.
Axiom proof_of_lookup_entail_wit_6 : lookup_entail_wit_6.
Axiom proof_of_lookup_return_wit_1 : lookup_return_wit_1.
Axiom proof_of_lookup_return_wit_2 : lookup_return_wit_2.
Axiom proof_of_tree_free_safety_wit_1 : tree_free_safety_wit_1.
Axiom proof_of_tree_free_entail_wit_1 : tree_free_entail_wit_1.
Axiom proof_of_tree_free_return_wit_1 : tree_free_return_wit_1.
Axiom proof_of_tree_free_return_wit_2 : tree_free_return_wit_2.
Axiom proof_of_tree_free_partial_solve_wit_1 : tree_free_partial_solve_wit_1.
Axiom proof_of_tree_free_partial_solve_wit_2 : tree_free_partial_solve_wit_2.
Axiom proof_of_tree_free_partial_solve_wit_3 : tree_free_partial_solve_wit_3.
Axiom proof_of_treebox_free_entail_wit_1 : treebox_free_entail_wit_1.
Axiom proof_of_treebox_free_return_wit_1 : treebox_free_return_wit_1.
Axiom proof_of_treebox_free_partial_solve_wit_1 : treebox_free_partial_solve_wit_1.
Axiom proof_of_treebox_free_partial_solve_wit_2 : treebox_free_partial_solve_wit_2.
Axiom proof_of_bst_build_safety_wit_1 : bst_build_safety_wit_1.
Axiom proof_of_bst_build_safety_wit_2 : bst_build_safety_wit_2.
Axiom proof_of_bst_build_entail_wit_1 : bst_build_entail_wit_1.
Axiom proof_of_bst_build_entail_wit_2 : bst_build_entail_wit_2.
Axiom proof_of_bst_build_entail_wit_3 : bst_build_entail_wit_3.
Axiom proof_of_bst_build_return_wit_1 : bst_build_return_wit_1.
Axiom proof_of_bst_build_partial_solve_wit_1 : bst_build_partial_solve_wit_1.
Axiom proof_of_bst_build_partial_solve_wit_2 : bst_build_partial_solve_wit_2.
Axiom proof_of_bst_build_partial_solve_wit_3_pure : bst_build_partial_solve_wit_3_pure.
Axiom proof_of_bst_build_partial_solve_wit_3 : bst_build_partial_solve_wit_3.
Axiom proof_of_bst_query_safety_wit_1 : bst_query_safety_wit_1.
Axiom proof_of_bst_query_safety_wit_2 : bst_query_safety_wit_2.
Axiom proof_of_bst_query_entail_wit_1 : bst_query_entail_wit_1.
Axiom proof_of_bst_query_entail_wit_2 : bst_query_entail_wit_2.
Axiom proof_of_bst_query_return_wit_1 : bst_query_return_wit_1.
Axiom proof_of_bst_query_partial_solve_wit_1 : bst_query_partial_solve_wit_1.
Axiom proof_of_bst_query_partial_solve_wit_2_pure : bst_query_partial_solve_wit_2_pure.
Axiom proof_of_bst_query_partial_solve_wit_2 : bst_query_partial_solve_wit_2.
Axiom proof_of_bst_query_partial_solve_wit_3 : bst_query_partial_solve_wit_3.
Axiom proof_of_bst_update_lookup_client_entail_wit_1 : bst_update_lookup_client_entail_wit_1.
Axiom proof_of_bst_update_lookup_client_return_wit_1 : bst_update_lookup_client_return_wit_1.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_1 : bst_update_lookup_client_partial_solve_wit_1.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_2_pure : bst_update_lookup_client_partial_solve_wit_2_pure.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_2 : bst_update_lookup_client_partial_solve_wit_2.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_3_pure : bst_update_lookup_client_partial_solve_wit_3_pure.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_3 : bst_update_lookup_client_partial_solve_wit_3.
Axiom proof_of_bst_update_lookup_client_partial_solve_wit_4 : bst_update_lookup_client_partial_solve_wit_4.

End VC_Correct.
