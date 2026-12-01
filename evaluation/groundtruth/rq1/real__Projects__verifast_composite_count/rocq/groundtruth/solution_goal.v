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
Require Import PVbench.Projects.verifast_composite_count.rocq.spec_lib.
Require Import PVbench.Projects.verifast_composite_count.rocq.helper_lib.
Local Open Scope sac.

(*----- Function subtree_get_count -----*)

Definition subtree_get_count_safety_wit_1 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (0 <= (Size (tree)))) (PreH2 : ((Size (tree)) <= 10000)) ,
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  (Subtree node_pre parent tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtree_get_count_safety_wit_2 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (0 <= (Size (tree)))) (PreH2 : ((Size (tree)) <= 10000)) ,
  ((( &( "result" ) )) # Int  |-> 0)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  (Subtree node_pre parent tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subtree_get_count_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre <> 0)) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  ((( &( "result" ) )) # Int  |-> 0)
  **  (Subtree node_pre parent tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  ((( &( "result" ) )) # Int  |->_)
) \/
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre <> 0)) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre parent tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
).

Definition subtree_get_count_return_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre = 0)) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre parent tree )
|--
  “ (0 = (Size (tree))) ”
  &&  (Subtree node_pre parent tree )
) \/
(
forall (node_pre: Z) (tree: Tree) (PreH1 : (node_pre = 0)) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  TT && emp 
|--
  “ (0 = (Size (tree))) ”
  &&  emp
).

Definition subtree_get_count_return_wit_1_split_goal_1 := 
forall (node_pre: Z) (tree: Tree) (PreH1 : (node_pre = 0)) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (0 = (Size (tree)))
.

Definition subtree_get_count_return_wit_2 := 
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
|--
  “ ((Size (tree)) = (Size (tree))) ”
  &&  (Subtree node_pre parent tree )
) \/
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
|--
  (Subtree node_pre parent tree )
).

Definition subtree_get_count_return_wit_2_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
|--
  (Subtree node_pre parent tree )
.

(*----- Function tree_get_count -----*)

Definition tree_get_count_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  “ (0 <= (Size (tree))) ” 
  &&  “ ((Size (tree)) <= 10000) ”
  &&  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  “ ((Size (tree)) <= 10000) ” 
  &&  “ (0 <= (Size (tree))) ”
  &&  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
).

Definition tree_get_count_entail_wit_1_split_goal_1 := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  “ ((Size (tree)) <= 10000) ”
.

Definition tree_get_count_entail_wit_1_split_goal_2 := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  “ (0 <= (Size (tree))) ”
.

Definition tree_get_count_entail_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
.

Definition tree_get_count_return_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (retval = (Size (tree))) ”
  &&  (View node_pre ctx tree )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View node_pre ctx tree )
).

Definition tree_get_count_return_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (0 <= (Size (tree)))) (PreH3 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View node_pre ctx tree )
.

Definition tree_get_count_partial_solve_wit_1_pure := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (0 <= (Size (tree)))) (PreH2 : ((Size (tree)) <= 10000)) ,
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (0 <= (Size (tree))) ” 
  &&  “ ((Size (tree)) <= 10000) ”
.

Definition tree_get_count_partial_solve_wit_1_aux := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (0 <= (Size (tree)))) (PreH2 : ((Size (tree)) <= 10000)) ,
  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (0 <= (Size (tree))) ” 
  &&  “ ((Size (tree)) <= 10000) ” 
  &&  “ (0 <= (Size (tree))) ” 
  &&  “ ((Size (tree)) <= 10000) ”
  &&  (Subtree node_pre (Parent (ctx)) tree )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
.

Definition tree_get_count_partial_solve_wit_1 := tree_get_count_partial_solve_wit_1_pure -> tree_get_count_partial_solve_wit_1_aux.

(*----- Function fixup_ancestors -----*)

Definition fixup_ancestors_safety_wit_1 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (Fits ctx count_pre )) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  (Above node_pre parent_pre old_count ctx )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fixup_ancestors_safety_wit_2 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (ctx <> Top)) (PreH2 : (parent_pre <> 0)) (PreH3 : (parent_pre = (Parent (ctx)))) (PreH4 : (grandparent = (Parent ((Outer (ctx)))))) (PreH5 : (Shape ctx node_pre parent_pre left right )) (PreH6 : (Fits ctx count_pre )) (PreH7 : (0 <= count_pre)) (PreH8 : (0 <= (Size ((Sibling (ctx)))))) (PreH9 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fixup_ancestors_safety_wit_3 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (ctx <> Top)) (PreH2 : (parent_pre <> 0)) (PreH3 : (parent_pre = (Parent (ctx)))) (PreH4 : (grandparent = (Parent ((Outer (ctx)))))) (PreH5 : (Shape ctx node_pre parent_pre left right )) (PreH6 : (Fits ctx count_pre )) (PreH7 : (0 <= count_pre)) (PreH8 : (0 <= (Size ((Sibling (ctx)))))) (PreH9 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "right_count" ) )) # Int  |->_)
  **  ((( &( "left_count" ) )) # Int  |-> 0)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fixup_ancestors_safety_wit_4 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> count_pre)
  **  ((( &( "right_count" ) )) # Int  |-> retval)
|--
  “ (((1 + count_pre ) + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((1 + count_pre ) + retval )) ”
.

Definition fixup_ancestors_safety_wit_5 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> count_pre)
  **  ((( &( "right_count" ) )) # Int  |-> retval)
|--
  “ ((1 + count_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 + count_pre )) ”
.

Definition fixup_ancestors_safety_wit_6 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> count_pre)
  **  ((( &( "right_count" ) )) # Int  |-> retval)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fixup_ancestors_safety_wit_7 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "right_count" ) )) # Int  |-> count_pre)
|--
  “ (((1 + retval ) + count_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((1 + retval ) + count_pre )) ”
.

Definition fixup_ancestors_safety_wit_8 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "right_count" ) )) # Int  |-> count_pre)
|--
  “ ((1 + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (1 + retval )) ”
.

Definition fixup_ancestors_safety_wit_9 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "parent_count" ) )) # Int  |->_)
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "right_count" ) )) # Int  |-> count_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fixup_ancestors_entail_wit_1 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (parent_pre <> 0)) (PreH2 : (Fits ctx count_pre )) ,
  (Above node_pre parent_pre old_count ctx )
|--
  EX (left: Z)  (right: Z)  (grandparent: Z) ,
  “ (ctx <> Top) ” 
  &&  “ (parent_pre <> 0) ” 
  &&  “ (parent_pre = (Parent (ctx))) ” 
  &&  “ (grandparent = (Parent ((Outer (ctx))))) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (parent_pre <> 0)) (PreH2 : (Fits ctx count_pre )) ,
  (Above node_pre parent_pre old_count ctx )
|--
  EX (left: Z)  (right: Z) ,
  “ (ctx <> Top) ” 
  &&  “ (parent_pre <> 0) ” 
  &&  “ (parent_pre = (Parent (ctx))) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent ((Outer (ctx)))))
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre (Parent ((Outer (ctx)))) ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
).

Definition fixup_ancestors_entail_wit_2 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre = left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "right_count" ) )) # Int  |-> 0)
  **  ((( &( "left_count" ) )) # Int  |-> 0)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (node_pre = left) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre = left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
).

Definition fixup_ancestors_entail_wit_2_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre = left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_entail_wit_3 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre <> left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "right_count" ) )) # Int  |-> 0)
  **  ((( &( "left_count" ) )) # Int  |-> 0)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (node_pre <> left) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre <> left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
).

Definition fixup_ancestors_entail_wit_3_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre <> left)) (PreH2 : (ctx <> Top)) (PreH3 : (parent_pre <> 0)) (PreH4 : (parent_pre = (Parent (ctx)))) (PreH5 : (grandparent = (Parent ((Outer (ctx)))))) (PreH6 : (Shape ctx node_pre parent_pre left right )) (PreH7 : (Fits ctx count_pre )) (PreH8 : (0 <= count_pre)) (PreH9 : (0 <= (Size ((Sibling (ctx)))))) (PreH10 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_entail_wit_4_1 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + count_pre ) + retval ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> count_pre)
  **  ((( &( "right_count" ) )) # Int  |-> retval)
|--
  “ (Fits (Outer (ctx)) ((1 + count_pre ) + retval ) ) ” 
  &&  “ (((1 + count_pre ) + retval ) = ((1 + count_pre ) + (Size ((Sibling (ctx)))) )) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (grandparent = (Parent ((Outer (ctx))))) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + count_pre ) + retval ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (grandparent = (Parent ((Outer (ctx))))) ” 
  &&  “ (Shape ctx node_pre parent_pre node_pre right ) ” 
  &&  “ (Fits (Outer (ctx)) ((1 + count_pre ) + retval ) ) ”
  &&  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
).

Definition fixup_ancestors_entail_wit_4_1_split_goal_1 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (grandparent = (Parent ((Outer (ctx))))) ”
.

Definition fixup_ancestors_entail_wit_4_1_split_goal_2 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (Shape ctx node_pre parent_pre node_pre right ) ”
.

Definition fixup_ancestors_entail_wit_4_1_split_goal_3 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (Fits (Outer (ctx)) ((1 + count_pre ) + retval ) ) ”
.

Definition fixup_ancestors_entail_wit_4_1_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre = left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_entail_wit_4_2 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + retval ) + count_pre ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "right_count" ) )) # Int  |-> count_pre)
|--
  “ (Fits (Outer (ctx)) ((1 + retval ) + count_pre ) ) ” 
  &&  “ (((1 + retval ) + count_pre ) = ((1 + count_pre ) + (Size ((Sibling (ctx)))) )) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (grandparent = (Parent ((Outer (ctx))))) ”
  &&  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + retval ) + count_pre ))
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (grandparent = (Parent ((Outer (ctx))))) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (Fits (Outer (ctx)) ((1 + retval ) + count_pre ) ) ”
  &&  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
).

Definition fixup_ancestors_entail_wit_4_2_split_goal_1 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (grandparent = (Parent ((Outer (ctx))))) ”
.

Definition fixup_ancestors_entail_wit_4_2_split_goal_2 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (Shape ctx node_pre parent_pre left right ) ”
.

Definition fixup_ancestors_entail_wit_4_2_split_goal_3 := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (Fits (Outer (ctx)) ((1 + retval ) + count_pre ) ) ”
.

Definition fixup_ancestors_entail_wit_4_2_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (grandparent: Z) (retval: Z) (PreH1 : (retval = (Size ((Sibling (ctx)))))) (PreH2 : (node_pre <> left)) (PreH3 : (Fits ctx count_pre )) (PreH4 : (0 <= count_pre)) (PreH5 : (0 <= (Size ((Sibling (ctx)))))) (PreH6 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_return_wit_1 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (parent_pre = 0)) (PreH2 : (Fits ctx count_pre )) ,
  (Above node_pre parent_pre old_count ctx )
|--
  (Above node_pre parent_pre count_pre ctx )
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (parent_pre = 0)) (PreH2 : (Fits ctx count_pre )) ,
  (Above node_pre parent_pre old_count ctx )
|--
  (Above node_pre parent_pre count_pre ctx )
).

Definition fixup_ancestors_return_wit_1_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (PreH1 : (parent_pre = 0)) (PreH2 : (Fits ctx count_pre )) ,
  (Above node_pre parent_pre old_count ctx )
|--
  (Above node_pre parent_pre count_pre ctx )
.

Definition fixup_ancestors_return_wit_2 := 
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (ctx: Ctx) (parent_count: Z) (right: Z) (left: Z) (grandparent: Z) (PreH1 : (Fits (Outer (ctx)) parent_count )) (PreH2 : (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) ))) (PreH3 : (Shape ctx node_pre parent_pre left right )) (PreH4 : (grandparent = (Parent ((Outer (ctx)))))) ,
  (Above parent_pre grandparent parent_count (Outer (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
|--
  (Above node_pre parent_pre count_pre ctx )
) \/
(
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (ctx: Ctx) (parent_count: Z) (right: Z) (left: Z) (grandparent: Z) (PreH1 : (parent_count <= INT_MAX)) (PreH2 : (parent_count >= INT_MIN)) (PreH3 : (Fits (Outer (ctx)) parent_count )) (PreH4 : (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) ))) (PreH5 : (Shape ctx node_pre parent_pre left right )) (PreH6 : (grandparent = (Parent ((Outer (ctx)))))) ,
  (Above parent_pre grandparent parent_count (Outer (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
|--
  (Above node_pre parent_pre count_pre ctx )
).

Definition fixup_ancestors_return_wit_2_split_goal_spatial := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (ctx: Ctx) (parent_count: Z) (right: Z) (left: Z) (grandparent: Z) (PreH1 : (parent_count <= INT_MAX)) (PreH2 : (parent_count >= INT_MIN)) (PreH3 : (Fits (Outer (ctx)) parent_count )) (PreH4 : (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) ))) (PreH5 : (Shape ctx node_pre parent_pre left right )) (PreH6 : (grandparent = (Parent ((Outer (ctx)))))) ,
  (Above parent_pre grandparent parent_count (Outer (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
|--
  (Above node_pre parent_pre count_pre ctx )
.

Definition fixup_ancestors_partial_solve_wit_1_pure := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre = left)) (PreH2 : (Fits ctx count_pre )) (PreH3 : (0 <= count_pre)) (PreH4 : (0 <= (Size ((Sibling (ctx)))))) (PreH5 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |-> count_pre)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ ((Size ((Sibling (ctx)))) <= 10000) ”
.

Definition fixup_ancestors_partial_solve_wit_1_aux := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre = left)) (PreH2 : (Fits ctx count_pre )) (PreH3 : (0 <= count_pre)) (PreH4 : (0 <= (Size ((Sibling (ctx)))))) (PreH5 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree right parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ ((Size ((Sibling (ctx)))) <= 10000) ” 
  &&  “ (node_pre = left) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  (Subtree right parent_pre (Sibling (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_partial_solve_wit_1 := fixup_ancestors_partial_solve_wit_1_pure -> fixup_ancestors_partial_solve_wit_1_aux.

Definition fixup_ancestors_partial_solve_wit_2_pure := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre <> left)) (PreH2 : (Fits ctx count_pre )) (PreH3 : (0 <= count_pre)) (PreH4 : (0 <= (Size ((Sibling (ctx)))))) (PreH5 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ ((Size ((Sibling (ctx)))) <= 10000) ”
.

Definition fixup_ancestors_partial_solve_wit_2_aux := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (left: Z) (right: Z) (grandparent: Z) (PreH1 : (node_pre <> left)) (PreH2 : (Fits ctx count_pre )) (PreH3 : (0 <= count_pre)) (PreH4 : (0 <= (Size ((Sibling (ctx)))))) (PreH5 : (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000)) ,
  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Subtree left parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ ((Size ((Sibling (ctx)))) <= 10000) ” 
  &&  “ (node_pre <> left) ” 
  &&  “ (Fits ctx count_pre ) ” 
  &&  “ (0 <= count_pre) ” 
  &&  “ (0 <= (Size ((Sibling (ctx))))) ” 
  &&  “ (((count_pre + (Size ((Sibling (ctx)))) ) + 1 ) <= 10000) ”
  &&  (Subtree left parent_pre (Sibling (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> ((1 + old_count ) + (Size ((Sibling (ctx)))) ))
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
.

Definition fixup_ancestors_partial_solve_wit_2 := fixup_ancestors_partial_solve_wit_2_pure -> fixup_ancestors_partial_solve_wit_2_aux.

Definition fixup_ancestors_partial_solve_wit_3_pure := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (parent_count: Z) (right: Z) (left: Z) (grandparent: Z) (PreH1 : (Fits (Outer (ctx)) parent_count )) (PreH2 : (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) ))) (PreH3 : (Shape ctx node_pre parent_pre left right )) (PreH4 : (grandparent = (Parent ((Outer (ctx)))))) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "count" ) )) # Int  |-> count_pre)
  **  ((( &( "parent_count" ) )) # Int  |-> parent_count)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "grandparent" ) )) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (Fits (Outer (ctx)) parent_count ) ”
.

Definition fixup_ancestors_partial_solve_wit_3_aux := 
forall (count_pre: Z) (parent_pre: Z) (node_pre: Z) (old_count: Z) (ctx: Ctx) (parent_count: Z) (right: Z) (left: Z) (grandparent: Z) (PreH1 : (Fits (Outer (ctx)) parent_count )) (PreH2 : (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) ))) (PreH3 : (Shape ctx node_pre parent_pre left right )) (PreH4 : (grandparent = (Parent ((Outer (ctx)))))) ,
  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
  **  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
|--
  “ (Fits (Outer (ctx)) parent_count ) ” 
  &&  “ (Fits (Outer (ctx)) parent_count ) ” 
  &&  “ (parent_count = ((1 + count_pre ) + (Size ((Sibling (ctx)))) )) ” 
  &&  “ (Shape ctx node_pre parent_pre left right ) ” 
  &&  “ (grandparent = (Parent ((Outer (ctx))))) ”
  &&  (Above parent_pre grandparent ((1 + old_count ) + (Size ((Sibling (ctx)))) ) (Outer (ctx)) )
  **  ((&((parent_pre)  # "node" ->ₛ "left")) # Ptr  |-> left)
  **  ((&((parent_pre)  # "node" ->ₛ "right")) # Ptr  |-> right)
  **  ((&((parent_pre)  # "node" ->ₛ "parent")) # Ptr  |-> grandparent)
  **  ((&((parent_pre)  # "node" ->ₛ "count")) # Int  |-> parent_count)
  **  (Subtree (Root ((Sibling (ctx)))) parent_pre (Sibling (ctx)) )
.

Definition fixup_ancestors_partial_solve_wit_3 := fixup_ancestors_partial_solve_wit_3_pure -> fixup_ancestors_partial_solve_wit_3_aux.

(*----- Function tree_add_left -----*)

Definition tree_add_left_safety_wit_1 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_left = 0)) (PreH3 : (retval_right = 0)) (PreH4 : (retval_parent = 0)) (PreH5 : (retval_count = 0)) (PreH6 : (node_pre <> 0)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> retval_left)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> retval_parent)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> retval_count)
  **  ((( &( "n" ) )) # Ptr  |-> retval)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition tree_add_left_safety_wit_2 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_left = 0)) (PreH3 : (retval_right = 0)) (PreH4 : (retval_parent = 0)) (PreH5 : (retval_count = 0)) (PreH6 : (node_pre <> 0)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> retval_parent)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> retval_count)
  **  ((( &( "n" ) )) # Ptr  |-> retval)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition tree_add_left_safety_wit_3 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_left = 0)) (PreH3 : (retval_right = 0)) (PreH4 : (retval_parent = 0)) (PreH5 : (retval_count = 0)) (PreH6 : (node_pre <> 0)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> node_pre)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> retval_count)
  **  ((( &( "n" ) )) # Ptr  |-> retval)
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition tree_add_left_safety_wit_4 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
  **  (Above n node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition tree_add_left_entail_wit_1 := 
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (PreH1 : (node_pre <> 0)) (PreH2 : (Fits ctx (2 + (Size (rt)) ) )) ,
  (View node_pre ctx (Branch (node_pre) (Empty) (rt)) )
|--
  “ (node_pre <> 0) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
) \/
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (PreH1 : (node_pre <> 0)) (PreH2 : (Fits ctx (2 + (Size (rt)) ) )) ,
  (View node_pre ctx (Branch (node_pre) (Empty) (rt)) )
|--
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
).

Definition tree_add_left_entail_wit_1_split_goal_spatial := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (PreH1 : (node_pre <> 0)) (PreH2 : (Fits ctx (2 + (Size (rt)) ) )) ,
  (View node_pre ctx (Branch (node_pre) (Empty) (rt)) )
|--
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
.

Definition tree_add_left_entail_wit_2 := 
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_left = 0)) (PreH3 : (retval_right = 0)) (PreH4 : (retval_parent = 0)) (PreH5 : (retval_count = 0)) (PreH6 : (node_pre <> 0)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> node_pre)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> 1)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (retval <> 0) ” 
  &&  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ”
  &&  (Subtree retval node_pre (Branch (retval) (Empty) (Empty)) )
  **  (Above retval node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
) \/
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : ((1 + (Size (rt)) ) <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : ((1 + (Size (rt)) ) >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (retval_parent = 0)) (PreH9 : (retval_count = 0)) (PreH10 : (node_pre <> 0)) (PreH11 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> node_pre)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> 1)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ”
  &&  (Subtree retval node_pre (Branch (retval) (Empty) (Empty)) )
  **  (Above retval node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
).

Definition tree_add_left_entail_wit_2_split_goal_1 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : ((1 + (Size (rt)) ) <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : ((1 + (Size (rt)) ) >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (retval_parent = 0)) (PreH9 : (retval_count = 0)) (PreH10 : (node_pre <> 0)) (PreH11 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> node_pre)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> 1)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ”
.

Definition tree_add_left_entail_wit_2_split_goal_spatial := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (retval_count: Z) (retval_parent: Z) (retval_right: Z) (retval_left: Z) (retval: Z) (PreH1 : ((1 + (Size (rt)) ) <= INT_MAX)) (PreH2 : (1 <= INT_MAX)) (PreH3 : ((1 + (Size (rt)) ) >= INT_MIN)) (PreH4 : (1 >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_left = 0)) (PreH7 : (retval_right = 0)) (PreH8 : (retval_parent = 0)) (PreH9 : (retval_count = 0)) (PreH10 : (node_pre <> 0)) (PreH11 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((retval)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "right")) # Ptr  |-> 0)
  **  ((&((retval)  # "node" ->ₛ "parent")) # Ptr  |-> node_pre)
  **  ((&((retval)  # "node" ->ₛ "count")) # Int  |-> 1)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> retval)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  (Subtree retval node_pre (Branch (retval) (Empty) (Empty)) )
  **  (Above retval node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
.

Definition tree_add_left_return_wit_1 := 
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  (Above n node_pre 1 (FromLeft (ctx) (node_pre) (rt)) )
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
|--
  (View n (FromLeft (ctx) (node_pre) (rt)) (Branch (n) (Empty) (Empty)) )
) \/
(
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  (Above n node_pre 1 (FromLeft (ctx) (node_pre) (rt)) )
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
|--
  (View n (FromLeft (ctx) (node_pre) (rt)) (Branch (n) (Empty) (Empty)) )
).

Definition tree_add_left_return_wit_1_split_goal_spatial := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  (Above n node_pre 1 (FromLeft (ctx) (node_pre) (rt)) )
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
|--
  (View n (FromLeft (ctx) (node_pre) (rt)) (Branch (n) (Empty) (Empty)) )
.

Definition tree_add_left_partial_solve_wit_1 := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (PreH1 : (node_pre <> 0)) (PreH2 : (Fits ctx (2 + (Size (rt)) ) )) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
|--
  “ (node_pre <> 0) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> 0)
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (1 + (Size (rt)) ))
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (1 + (Size (rt)) ) ctx )
.

Definition tree_add_left_partial_solve_wit_2_pure := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
  **  (Above n node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
|--
  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ”
.

Definition tree_add_left_partial_solve_wit_2_aux := 
forall (node_pre: Z) (rt: Tree) (ctx: Ctx) (n: Z) (PreH1 : (n <> 0)) (PreH2 : (Fits (FromLeft (ctx) (node_pre) (rt)) 1 )) ,
  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
  **  (Above n node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
|--
  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ” 
  &&  “ (n <> 0) ” 
  &&  “ (Fits (FromLeft (ctx) (node_pre) (rt)) 1 ) ”
  &&  (Above n node_pre 0 (FromLeft (ctx) (node_pre) (rt)) )
  **  (Subtree n node_pre (Branch (n) (Empty) (Empty)) )
.

Definition tree_add_left_partial_solve_wit_2 := tree_add_left_partial_solve_wit_2_pure -> tree_add_left_partial_solve_wit_2_aux.

(*----- Function tree_get_parent -----*)

Definition tree_get_parent_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (ctx <> Top)) (PreH2 : (tree <> Empty)) (PreH3 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ” 
  &&  “ (ctx <> Top) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (ctx <> Top)) (PreH2 : (tree <> Empty)) (PreH3 : (Fits ctx (Size (tree)) )) ,
  (View node_pre ctx tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ” 
  &&  “ (ctx <> Top) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
).

Definition tree_get_parent_return_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) (PreH3 : (ctx <> Top)) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ ((Parent (ctx)) = (Parent (ctx))) ”
  &&  (View (Parent (ctx)) (Outer (ctx)) (Up (ctx) (tree)) )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : (node_pre <> 0)) (PreH4 : (tree = (Branch (node_pre) (lt) (rt)))) (PreH5 : (ctx <> Top)) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View (Parent (ctx)) (Outer (ctx)) (Up (ctx) (tree)) )
).

Definition tree_get_parent_return_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : (node_pre <> 0)) (PreH4 : (tree = (Branch (node_pre) (lt) (rt)))) (PreH5 : (ctx <> Top)) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View (Parent (ctx)) (Outer (ctx)) (Up (ctx) (tree)) )
.

(*----- Function tree_has_parent -----*)

Definition tree_has_parent_safety_wit_1 := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((( &( "parent" ) )) # Ptr  |-> (Parent (ctx)))
  **  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition tree_has_parent_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (tree <> Empty)) ,
  (View node_pre ctx tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (PreH1 : (tree <> Empty)) ,
  (View node_pre ctx tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
).

Definition tree_has_parent_return_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Parent (ctx)) = 0)) (PreH2 : (node_pre <> 0)) (PreH3 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 0 ) ”
  &&  (View node_pre ctx tree )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) = 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 0 ) ”
  &&  (View node_pre ctx tree )
).

Definition tree_has_parent_return_wit_1_split_goal_1 := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) = 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 0 ) ”
.

Definition tree_has_parent_return_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) = 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View node_pre ctx tree )
.

Definition tree_has_parent_return_wit_2 := 
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Parent (ctx)) <> 0)) (PreH2 : (node_pre <> 0)) (PreH3 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 1 ) ”
  &&  (View node_pre ctx tree )
) \/
(
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) <> 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 1 ) ”
  &&  (View node_pre ctx tree )
).

Definition tree_has_parent_return_wit_2_split_goal_1 := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) <> 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  “ (HasParent ctx 1 ) ”
.

Definition tree_has_parent_return_wit_2_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (ctx: Ctx) (lt: Tree) (rt: Tree) (PreH1 : ((Size (tree)) <= INT_MAX)) (PreH2 : ((Size (tree)) >= INT_MIN)) (PreH3 : ((Parent (ctx)) <> 0)) (PreH4 : (node_pre <> 0)) (PreH5 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> (Parent (ctx)))
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
  **  (Above node_pre (Parent (ctx)) (Size (tree)) ctx )
|--
  (View node_pre ctx tree )
.

(*----- Function dispose_node -----*)

Definition dispose_node_safety_wit_1 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) ,
  ((( &( "node" ) )) # Ptr  |-> node_pre)
  **  (Subtree node_pre parent tree )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dispose_node_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre <> 0)) ,
  (Subtree node_pre parent tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
) \/
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre <> 0)) ,
  (Subtree node_pre parent tree )
|--
  EX (lt: Tree)  (rt: Tree) ,
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
).

Definition dispose_node_return_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre = 0)) ,
  (Subtree node_pre parent tree )
|--
  TT && emp 
) \/
(
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre = 0)) ,
  (Subtree node_pre parent tree )
|--
  TT && emp 
).

Definition dispose_node_return_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (PreH1 : (node_pre = 0)) ,
  (Subtree node_pre parent tree )
|--
  TT && emp 
.

Definition dispose_node_return_wit_2 := 
forall (node_pre: Z) (tree: Tree) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  TT && emp 
|--
  TT && emp 
.

Definition dispose_node_partial_solve_wit_1 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (lt)) node_pre lt )
  **  (Subtree (Root (rt)) node_pre rt )
|--
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  (Subtree (Root (lt)) node_pre lt )
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (rt)) node_pre rt )
.

Definition dispose_node_partial_solve_wit_2 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
  **  (Subtree (Root (rt)) node_pre rt )
|--
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  (Subtree (Root (rt)) node_pre rt )
  **  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
.

Definition dispose_node_partial_solve_wit_3 := 
forall (node_pre: Z) (tree: Tree) (parent: Z) (lt: Tree) (rt: Tree) (PreH1 : (node_pre <> 0)) (PreH2 : (tree = (Branch (node_pre) (lt) (rt)))) ,
  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
|--
  “ (node_pre <> 0) ” 
  &&  “ (tree = (Branch (node_pre) (lt) (rt))) ”
  &&  ((&((node_pre)  # "node" ->ₛ "left")) # Ptr  |-> (Root (lt)))
  **  ((&((node_pre)  # "node" ->ₛ "right")) # Ptr  |-> (Root (rt)))
  **  ((&((node_pre)  # "node" ->ₛ "parent")) # Ptr  |-> parent)
  **  ((&((node_pre)  # "node" ->ₛ "count")) # Int  |-> (Size (tree)))
.

(*----- Function tree_dispose -----*)

Definition tree_dispose_entail_wit_1 := 
(
forall (node_pre: Z) (tree: Tree) ,
  (View node_pre Top tree )
|--
  (Subtree node_pre 0 tree )
) \/
(
forall (node_pre: Z) (tree: Tree) ,
  (View node_pre Top tree )
|--
  (Subtree node_pre 0 tree )
).

Definition tree_dispose_entail_wit_1_split_goal_spatial := 
forall (node_pre: Z) (tree: Tree) ,
  (View node_pre Top tree )
|--
  (Subtree node_pre 0 tree )
.

Definition tree_dispose_return_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

Definition tree_dispose_partial_solve_wit_1 := 
forall (node_pre: Z) (tree: Tree) ,
  (Subtree node_pre 0 tree )
|--
  (Subtree node_pre 0 tree )
.

(*----- Function composite_insert_count_client -----*)

Definition composite_insert_count_client_safety_wit_1 := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (View retval_2 (Outer ((FromLeft (ctx) (focus_pre) (rt)))) (Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval) (Empty) (Empty)))) )
  **  ((( &( "node" ) )) # Ptr  |-> retval_2)
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition composite_insert_count_client_safety_wit_2 := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (PreH1 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (tree <> Empty)) (PreH8 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH9 : (Fits current (Size (tree)) )) (PreH10 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH11 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (View node current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition composite_insert_count_client_safety_wit_3 := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((Zlength (old)) = n_pre)) (PreH8 : (tree <> Empty)) (PreH9 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH10 : (Fits current (Size (tree)) )) (PreH11 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH12 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  (View node current tree )
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition composite_insert_count_client_safety_wit_4 := 
forall (counts_pre: Z) (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (node: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (View node Top tree )
  **  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition composite_insert_count_client_safety_wit_5 := 
forall (counts_pre: Z) (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (node: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (View node Top tree )
  **  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition composite_insert_count_client_entail_wit_1 := 
(
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  (View retval (Outer ((FromLeft (ctx) (focus_pre) (rt)))) (Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval_2)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  EX (current: Ctx)  (tree: Tree) ,
  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + 0 ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth (0) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View retval current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (0) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (0) (n_pre) (old)))) )
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
) \/
(
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  TT && emp 
|--
  “ ((Total ((Outer ((FromLeft (ctx) (focus_pre) (rt))))) ((Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))))) = (Total (ctx) ((2 + (Size (rt)) )))) ” 
  &&  “ ((Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))) = (Znth (0) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ (Fits (Outer ((FromLeft (ctx) (focus_pre) (rt)))) (Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))) ) ” 
  &&  “ (((Depth ((Outer ((FromLeft (ctx) (focus_pre) (rt)))))) + 0 ) = (Depth (ctx))) ” 
  &&  “ ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))) <> Empty) ” 
  &&  “ (old = (app ((sublist (0) (0) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (0) (n_pre) (old))))) ”
  &&  emp
).

Definition composite_insert_count_client_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  ((Total ((Outer ((FromLeft (ctx) (focus_pre) (rt))))) ((Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))))) = (Total (ctx) ((2 + (Size (rt)) ))))
.

Definition composite_insert_count_client_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  ((Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))) = (Znth (0) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))
.

Definition composite_insert_count_client_entail_wit_1_split_goal_3 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  (Fits (Outer ((FromLeft (ctx) (focus_pre) (rt)))) (Size ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))))) )
.

Definition composite_insert_count_client_entail_wit_1_split_goal_4 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  (((Depth ((Outer ((FromLeft (ctx) (focus_pre) (rt)))))) + 0 ) = (Depth (ctx)))
.

Definition composite_insert_count_client_entail_wit_1_split_goal_5 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval_2: Z) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  ((Up ((FromLeft (ctx) (focus_pre) (rt))) ((Branch (retval_2) (Empty) (Empty)))) <> Empty)
.

Definition composite_insert_count_client_entail_wit_1_split_goal_6 := 
forall (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (retval = (Parent ((FromLeft (ctx) (focus_pre) (rt)))))) (PreH2 : (focus_pre <> 0)) (PreH3 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : (Fits ctx (2 + (Size (rt)) ) )) (PreH7 : ((Zlength (old)) = n_pre)) ,
  (old = (app ((sublist (0) (0) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (0) (n_pre) (old)))))
.

Definition composite_insert_count_client_entail_wit_2 := 
(
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View retval (Outer (current_2)) (Up (current_2) (tree_2)) )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval_2) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
|--
  EX (current: Ctx)  (tree: Tree) ,
  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + (i + 1 ) ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View retval current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist ((i + 1 )) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  TT && emp 
|--
  “ ((Total ((Outer (current_2))) ((Size ((Up (current_2) (tree_2)))))) = (Total (ctx) ((2 + (Size (rt)) )))) ” 
  &&  “ ((Size ((Up (current_2) (tree_2)))) = (Znth ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ (Fits (Outer (current_2)) (Size ((Up (current_2) (tree_2)))) ) ” 
  &&  “ (((Depth ((Outer (current_2)))) + (i + 1 ) ) = (Depth (ctx))) ” 
  &&  “ ((Up (current_2) (tree_2)) <> Empty) ” 
  &&  “ ((i + 1 ) < n_pre) ” 
  &&  “ ((replace_Znth (i) (retval_2) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) = (app ((sublist (0) ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist ((i + 1 )) (n_pre) (old))))) ”
  &&  emp
).

Definition composite_insert_count_client_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((Total ((Outer (current_2))) ((Size ((Up (current_2) (tree_2)))))) = (Total (ctx) ((2 + (Size (rt)) ))))
.

Definition composite_insert_count_client_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((Size ((Up (current_2) (tree_2)))) = (Znth ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))
.

Definition composite_insert_count_client_entail_wit_2_split_goal_3 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (Fits (Outer (current_2)) (Size ((Up (current_2) (tree_2)))) )
.

Definition composite_insert_count_client_entail_wit_2_split_goal_4 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (((Depth ((Outer (current_2)))) + (i + 1 ) ) = (Depth (ctx)))
.

Definition composite_insert_count_client_entail_wit_2_split_goal_5 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((Up (current_2) (tree_2)) <> Empty)
.

Definition composite_insert_count_client_entail_wit_2_split_goal_6 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((i + 1 ) < n_pre)
.

Definition composite_insert_count_client_entail_wit_2_split_goal_7 := 
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (current_2: Ctx) (tree_2: Tree) (i: Z) (retval_2: Z) (retval_3: Z) (retval: Z) (PreH1 : (retval = (Parent (current_2)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (HasParent current_2 retval_3 )) (PreH4 : (retval_2 = (Size (tree_2)))) (PreH5 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH6 : (1 <= n_pre)) (PreH7 : (n_pre <= 10000)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : ((Zlength (old)) = n_pre)) (PreH11 : (tree_2 <> Empty)) (PreH12 : (((Depth (current_2)) + i ) = (Depth (ctx)))) (PreH13 : (Fits current_2 (Size (tree_2)) )) (PreH14 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH15 : ((Total (current_2) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((replace_Znth (i) (retval_2) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) = (app ((sublist (0) ((i + 1 )) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist ((i + 1 )) (n_pre) (old)))))
.

Definition composite_insert_count_client_entail_wit_3 := 
(
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree_2: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (HasParent current retval_2 )) (PreH3 : (retval = (Size (tree_2)))) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : ((Zlength (old)) = n_pre)) (PreH10 : (tree_2 <> Empty)) (PreH11 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH12 : (Fits current (Size (tree_2)) )) (PreH13 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH14 : ((Total (current) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree_2 )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
|--
  EX (tree: Tree) ,
  “ ((i + 1 ) = n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node Top tree )
  **  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree_2: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (HasParent current retval_2 )) (PreH3 : (retval = (Size (tree_2)))) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : ((Zlength (old)) = n_pre)) (PreH10 : (tree_2 <> Empty)) (PreH11 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH12 : (Fits current (Size (tree_2)) )) (PreH13 : ((Size (tree_2)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH14 : ((Total (current) ((Size (tree_2)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree_2 )
|--
  EX (tree: Tree) ,
  “ ((replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) = (CountPath (ctx) ((2 + (Size (rt)) )))) ” 
  &&  “ ((i + 1 ) = n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node Top tree )
).

Definition composite_insert_count_client_return_wit_1 := 
(
forall (counts_pre: Z) (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
|--
  “ ((Znth (i - 1 ) (CountPath (ctx) ((2 + (Size (rt)) ))) 0) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
) \/
(
forall (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  TT && emp 
|--
  “ ((Znth (n_pre - 1 ) (CountPath (ctx) ((2 + (Size (rt)) ))) 0) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  emp
).

Definition composite_insert_count_client_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((Znth (n_pre - 1 ) (CountPath (ctx) ((2 + (Size (rt)) ))) 0) = (Total (ctx) ((2 + (Size (rt)) ))))
.

Definition composite_insert_count_client_partial_solve_wit_1_pure := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (PreH1 : (focus_pre <> 0)) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (Fits ctx (2 + (Size (rt)) ) )) (PreH6 : ((Zlength (old)) = n_pre)) ,
  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (View focus_pre ctx (Branch (focus_pre) (Empty) (rt)) )
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (focus_pre <> 0) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ”
.

Definition composite_insert_count_client_partial_solve_wit_1_aux := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (PreH1 : (focus_pre <> 0)) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (Fits ctx (2 + (Size (rt)) ) )) (PreH6 : ((Zlength (old)) = n_pre)) ,
  (View focus_pre ctx (Branch (focus_pre) (Empty) (rt)) )
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (focus_pre <> 0) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ” 
  &&  “ (focus_pre <> 0) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (View focus_pre ctx (Branch (focus_pre) (Empty) (rt)) )
  **  (IntArray.full counts_pre n_pre old )
.

Definition composite_insert_count_client_partial_solve_wit_1 := composite_insert_count_client_partial_solve_wit_1_pure -> composite_insert_count_client_partial_solve_wit_1_aux.

Definition composite_insert_count_client_partial_solve_wit_2_pure := 
(
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (focus_pre <> 0)) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (Fits ctx (2 + (Size (rt)) ) )) (PreH6 : ((Zlength (old)) = n_pre)) ,
  ((( &( "node" ) )) # Ptr  |->_)
  **  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (Fits (FromLeft (ctx) (focus_pre) (rt)) (Size ((Branch (retval) (Empty) (Empty)))) ) ” 
  &&  “ ((Branch (retval) (Empty) (Empty)) <> Empty) ” 
  &&  “ ((FromLeft (ctx) (focus_pre) (rt)) <> Top) ”
) \/
(
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (focus_pre <> 0)) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) (PreH8 : ((Zlength (old)) = n_pre)) ,
  ((( &( "node" ) )) # Ptr  |->_)
  **  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ ((FromLeft (ctx) (focus_pre) (rt)) <> Top) ” 
  &&  “ ((Branch (retval) (Empty) (Empty)) <> Empty) ” 
  &&  “ (Fits (FromLeft (ctx) (focus_pre) (rt)) (Size ((Branch (retval) (Empty) (Empty)))) ) ”
).

Definition composite_insert_count_client_partial_solve_wit_2_pure_split_goal_1 := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (focus_pre <> 0)) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) (PreH8 : ((Zlength (old)) = n_pre)) ,
  ((( &( "node" ) )) # Ptr  |->_)
  **  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ ((FromLeft (ctx) (focus_pre) (rt)) <> Top) ”
.

Definition composite_insert_count_client_partial_solve_wit_2_pure_split_goal_2 := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (focus_pre <> 0)) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) (PreH8 : ((Zlength (old)) = n_pre)) ,
  ((( &( "node" ) )) # Ptr  |->_)
  **  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ ((Branch (retval) (Empty) (Empty)) <> Empty) ”
.

Definition composite_insert_count_client_partial_solve_wit_2_pure_split_goal_3 := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (focus_pre <> 0)) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (Fits ctx (2 + (Size (rt)) ) )) (PreH8 : ((Zlength (old)) = n_pre)) ,
  ((( &( "node" ) )) # Ptr  |->_)
  **  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  ((( &( "leaf" ) )) # Ptr  |-> retval)
  **  ((( &( "focus" ) )) # Ptr  |-> focus_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (Fits (FromLeft (ctx) (focus_pre) (rt)) (Size ((Branch (retval) (Empty) (Empty)))) ) ”
.

Definition composite_insert_count_client_partial_solve_wit_2_aux := 
forall (counts_pre: Z) (n_pre: Z) (focus_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (retval: Z) (PreH1 : (focus_pre <> 0)) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (Fits ctx (2 + (Size (rt)) ) )) (PreH6 : ((Zlength (old)) = n_pre)) ,
  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  (IntArray.full counts_pre n_pre old )
|--
  “ (Fits (FromLeft (ctx) (focus_pre) (rt)) (Size ((Branch (retval) (Empty) (Empty)))) ) ” 
  &&  “ ((Branch (retval) (Empty) (Empty)) <> Empty) ” 
  &&  “ ((FromLeft (ctx) (focus_pre) (rt)) <> Top) ” 
  &&  “ (focus_pre <> 0) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (Fits ctx (2 + (Size (rt)) ) ) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (View retval (FromLeft (ctx) (focus_pre) (rt)) (Branch (retval) (Empty) (Empty)) )
  **  (IntArray.full counts_pre n_pre old )
.

Definition composite_insert_count_client_partial_solve_wit_2 := composite_insert_count_client_partial_solve_wit_2_pure -> composite_insert_count_client_partial_solve_wit_2_aux.

Definition composite_insert_count_client_partial_solve_wit_3_pure := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (PreH1 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (tree <> Empty)) (PreH8 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH9 : (Fits current (Size (tree)) )) (PreH10 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH11 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  (View node current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (Fits current (Size (tree)) ) ”
.

Definition composite_insert_count_client_partial_solve_wit_3_aux := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (PreH1 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (tree <> Empty)) (PreH8 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH9 : (Fits current (Size (tree)) )) (PreH10 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH11 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
|--
  “ (Fits current (Size (tree)) ) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + i ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
.

Definition composite_insert_count_client_partial_solve_wit_3 := composite_insert_count_client_partial_solve_wit_3_pure -> composite_insert_count_client_partial_solve_wit_3_aux.

Definition composite_insert_count_client_partial_solve_wit_4 := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((Zlength (old)) = n_pre)) (PreH8 : (tree <> Empty)) (PreH9 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH10 : (Fits current (Size (tree)) )) (PreH11 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH12 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
|--
  “ (retval = (Size (tree))) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + i ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (((counts_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counts_pre i 0 n_pre (app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))) )
  **  (View node current tree )
.

Definition composite_insert_count_client_partial_solve_wit_5_pure := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((Zlength (old)) = n_pre)) (PreH8 : (tree <> Empty)) (PreH9 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH10 : (Fits current (Size (tree)) )) (PreH11 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH12 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  (View node current tree )
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (tree <> Empty) ”
.

Definition composite_insert_count_client_partial_solve_wit_5_aux := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (PreH1 : (retval = (Size (tree)))) (PreH2 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : ((Zlength (old)) = n_pre)) (PreH8 : (tree <> Empty)) (PreH9 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH10 : (Fits current (Size (tree)) )) (PreH11 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH12 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  (View node current tree )
|--
  “ (tree <> Empty) ” 
  &&  “ (retval = (Size (tree))) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + i ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
.

Definition composite_insert_count_client_partial_solve_wit_5 := composite_insert_count_client_partial_solve_wit_5_pure -> composite_insert_count_client_partial_solve_wit_5_aux.

Definition composite_insert_count_client_partial_solve_wit_6_pure := 
(
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (HasParent current retval_2 )) (PreH3 : (retval = (Size (tree)))) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : ((Zlength (old)) = n_pre)) (PreH10 : (tree <> Empty)) (PreH11 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH12 : (Fits current (Size (tree)) )) (PreH13 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH14 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (tree <> Empty) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ (current <> Top) ”
) \/
(
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : ((i + 1 ) <= INT_MAX)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((i + 1 ) >= INT_MIN)) (PreH4 : (n_pre >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (HasParent current retval_2 )) (PreH7 : (retval = (Size (tree)))) (PreH8 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : ((Zlength (old)) = n_pre)) (PreH14 : (tree <> Empty)) (PreH15 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH16 : (Fits current (Size (tree)) )) (PreH17 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH18 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (current <> Top) ”
).

Definition composite_insert_count_client_partial_solve_wit_6_pure_split_goal_1 := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : ((i + 1 ) <= INT_MAX)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : ((i + 1 ) >= INT_MIN)) (PreH4 : (n_pre >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (HasParent current retval_2 )) (PreH7 : (retval = (Size (tree)))) (PreH8 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : ((Zlength (old)) = n_pre)) (PreH14 : (tree <> Empty)) (PreH15 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH16 : (Fits current (Size (tree)) )) (PreH17 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH18 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
  **  ((( &( "counts" ) )) # Ptr  |-> counts_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "node" ) )) # Ptr  |-> node)
  **  ((( &( "leaf" ) )) # Ptr  |->_)
  **  ((( &( "focus" ) )) # Ptr  |->_)
|--
  “ (current <> Top) ”
.

Definition composite_insert_count_client_partial_solve_wit_6_aux := 
forall (counts_pre: Z) (n_pre: Z) (old: (@list Z)) (rt: Tree) (ctx: Ctx) (node: Z) (current: Ctx) (tree: Tree) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (HasParent current retval_2 )) (PreH3 : (retval = (Size (tree)))) (PreH4 : (n_pre = ((Depth (ctx)) + 1 ))) (PreH5 : (1 <= n_pre)) (PreH6 : (n_pre <= 10000)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : ((Zlength (old)) = n_pre)) (PreH10 : (tree <> Empty)) (PreH11 : (((Depth (current)) + i ) = (Depth (ctx)))) (PreH12 : (Fits current (Size (tree)) )) (PreH13 : ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0)))) (PreH14 : ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
|--
  “ (tree <> Empty) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ (current <> Top) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (HasParent current retval_2 ) ” 
  &&  “ (retval = (Size (tree))) ” 
  &&  “ (n_pre = ((Depth (ctx)) + 1 )) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (tree <> Empty) ” 
  &&  “ (((Depth (current)) + i ) = (Depth (ctx))) ” 
  &&  “ (Fits current (Size (tree)) ) ” 
  &&  “ ((Size (tree)) = (Znth (i) ((CountPath (ctx) ((2 + (Size (rt)) )))) (0))) ” 
  &&  “ ((Total (current) ((Size (tree)))) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node current tree )
  **  (IntArray.full counts_pre n_pre (replace_Znth (i) (retval) ((app ((sublist (0) (i) ((CountPath (ctx) ((2 + (Size (rt)) )))))) ((sublist (i) (n_pre) (old)))))) )
.

Definition composite_insert_count_client_partial_solve_wit_6 := composite_insert_count_client_partial_solve_wit_6_pure -> composite_insert_count_client_partial_solve_wit_6_aux.

Definition composite_insert_count_client_partial_solve_wit_7 := 
forall (counts_pre: Z) (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (node: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (View node Top tree )
  **  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
|--
  “ (i = n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (((counts_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) (CountPath (ctx) ((2 + (Size (rt)) ))) 0))
  **  (IntArray.missing_i counts_pre (i - 1 ) 0 n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
  **  (View node Top tree )
.

Definition composite_insert_count_client_partial_solve_wit_8 := 
forall (counts_pre: Z) (n_pre: Z) (rt: Tree) (ctx: Ctx) (tree: Tree) (i: Z) (node: Z) (PreH1 : (i = n_pre)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) ))))) ,
  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
  **  (View node Top tree )
|--
  “ (i = n_pre) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Size (tree)) = (Total (ctx) ((2 + (Size (rt)) )))) ”
  &&  (View node Top tree )
  **  (IntArray.full counts_pre n_pre (CountPath (ctx) ((2 + (Size (rt)) ))) )
.

Module Type VC_Correct.


Axiom proof_of_subtree_get_count_safety_wit_1 : subtree_get_count_safety_wit_1.
Axiom proof_of_subtree_get_count_safety_wit_2 : subtree_get_count_safety_wit_2.
Axiom proof_of_subtree_get_count_entail_wit_1 : subtree_get_count_entail_wit_1.
Axiom proof_of_subtree_get_count_return_wit_1 : subtree_get_count_return_wit_1.
Axiom proof_of_subtree_get_count_return_wit_2 : subtree_get_count_return_wit_2.
Axiom proof_of_tree_get_count_entail_wit_1 : tree_get_count_entail_wit_1.
Axiom proof_of_tree_get_count_return_wit_1 : tree_get_count_return_wit_1.
Axiom proof_of_tree_get_count_partial_solve_wit_1_pure : tree_get_count_partial_solve_wit_1_pure.
Axiom proof_of_tree_get_count_partial_solve_wit_1 : tree_get_count_partial_solve_wit_1.
Axiom proof_of_fixup_ancestors_safety_wit_1 : fixup_ancestors_safety_wit_1.
Axiom proof_of_fixup_ancestors_safety_wit_2 : fixup_ancestors_safety_wit_2.
Axiom proof_of_fixup_ancestors_safety_wit_3 : fixup_ancestors_safety_wit_3.
Axiom proof_of_fixup_ancestors_safety_wit_4 : fixup_ancestors_safety_wit_4.
Axiom proof_of_fixup_ancestors_safety_wit_5 : fixup_ancestors_safety_wit_5.
Axiom proof_of_fixup_ancestors_safety_wit_6 : fixup_ancestors_safety_wit_6.
Axiom proof_of_fixup_ancestors_safety_wit_7 : fixup_ancestors_safety_wit_7.
Axiom proof_of_fixup_ancestors_safety_wit_8 : fixup_ancestors_safety_wit_8.
Axiom proof_of_fixup_ancestors_safety_wit_9 : fixup_ancestors_safety_wit_9.
Axiom proof_of_fixup_ancestors_entail_wit_1 : fixup_ancestors_entail_wit_1.
Axiom proof_of_fixup_ancestors_entail_wit_2 : fixup_ancestors_entail_wit_2.
Axiom proof_of_fixup_ancestors_entail_wit_3 : fixup_ancestors_entail_wit_3.
Axiom proof_of_fixup_ancestors_entail_wit_4_1 : fixup_ancestors_entail_wit_4_1.
Axiom proof_of_fixup_ancestors_entail_wit_4_2 : fixup_ancestors_entail_wit_4_2.
Axiom proof_of_fixup_ancestors_return_wit_1 : fixup_ancestors_return_wit_1.
Axiom proof_of_fixup_ancestors_return_wit_2 : fixup_ancestors_return_wit_2.
Axiom proof_of_fixup_ancestors_partial_solve_wit_1_pure : fixup_ancestors_partial_solve_wit_1_pure.
Axiom proof_of_fixup_ancestors_partial_solve_wit_1 : fixup_ancestors_partial_solve_wit_1.
Axiom proof_of_fixup_ancestors_partial_solve_wit_2_pure : fixup_ancestors_partial_solve_wit_2_pure.
Axiom proof_of_fixup_ancestors_partial_solve_wit_2 : fixup_ancestors_partial_solve_wit_2.
Axiom proof_of_fixup_ancestors_partial_solve_wit_3_pure : fixup_ancestors_partial_solve_wit_3_pure.
Axiom proof_of_fixup_ancestors_partial_solve_wit_3 : fixup_ancestors_partial_solve_wit_3.
Axiom proof_of_tree_add_left_safety_wit_1 : tree_add_left_safety_wit_1.
Axiom proof_of_tree_add_left_safety_wit_2 : tree_add_left_safety_wit_2.
Axiom proof_of_tree_add_left_safety_wit_3 : tree_add_left_safety_wit_3.
Axiom proof_of_tree_add_left_safety_wit_4 : tree_add_left_safety_wit_4.
Axiom proof_of_tree_add_left_entail_wit_1 : tree_add_left_entail_wit_1.
Axiom proof_of_tree_add_left_entail_wit_2 : tree_add_left_entail_wit_2.
Axiom proof_of_tree_add_left_return_wit_1 : tree_add_left_return_wit_1.
Axiom proof_of_tree_add_left_partial_solve_wit_1 : tree_add_left_partial_solve_wit_1.
Axiom proof_of_tree_add_left_partial_solve_wit_2_pure : tree_add_left_partial_solve_wit_2_pure.
Axiom proof_of_tree_add_left_partial_solve_wit_2 : tree_add_left_partial_solve_wit_2.
Axiom proof_of_tree_get_parent_entail_wit_1 : tree_get_parent_entail_wit_1.
Axiom proof_of_tree_get_parent_return_wit_1 : tree_get_parent_return_wit_1.
Axiom proof_of_tree_has_parent_safety_wit_1 : tree_has_parent_safety_wit_1.
Axiom proof_of_tree_has_parent_entail_wit_1 : tree_has_parent_entail_wit_1.
Axiom proof_of_tree_has_parent_return_wit_1 : tree_has_parent_return_wit_1.
Axiom proof_of_tree_has_parent_return_wit_2 : tree_has_parent_return_wit_2.
Axiom proof_of_dispose_node_safety_wit_1 : dispose_node_safety_wit_1.
Axiom proof_of_dispose_node_entail_wit_1 : dispose_node_entail_wit_1.
Axiom proof_of_dispose_node_return_wit_1 : dispose_node_return_wit_1.
Axiom proof_of_dispose_node_return_wit_2 : dispose_node_return_wit_2.
Axiom proof_of_dispose_node_partial_solve_wit_1 : dispose_node_partial_solve_wit_1.
Axiom proof_of_dispose_node_partial_solve_wit_2 : dispose_node_partial_solve_wit_2.
Axiom proof_of_dispose_node_partial_solve_wit_3 : dispose_node_partial_solve_wit_3.
Axiom proof_of_tree_dispose_entail_wit_1 : tree_dispose_entail_wit_1.
Axiom proof_of_tree_dispose_return_wit_1 : tree_dispose_return_wit_1.
Axiom proof_of_tree_dispose_partial_solve_wit_1 : tree_dispose_partial_solve_wit_1.
Axiom proof_of_composite_insert_count_client_safety_wit_1 : composite_insert_count_client_safety_wit_1.
Axiom proof_of_composite_insert_count_client_safety_wit_2 : composite_insert_count_client_safety_wit_2.
Axiom proof_of_composite_insert_count_client_safety_wit_3 : composite_insert_count_client_safety_wit_3.
Axiom proof_of_composite_insert_count_client_safety_wit_4 : composite_insert_count_client_safety_wit_4.
Axiom proof_of_composite_insert_count_client_safety_wit_5 : composite_insert_count_client_safety_wit_5.
Axiom proof_of_composite_insert_count_client_entail_wit_1 : composite_insert_count_client_entail_wit_1.
Axiom proof_of_composite_insert_count_client_entail_wit_2 : composite_insert_count_client_entail_wit_2.
Axiom proof_of_composite_insert_count_client_entail_wit_3 : composite_insert_count_client_entail_wit_3.
Axiom proof_of_composite_insert_count_client_return_wit_1 : composite_insert_count_client_return_wit_1.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_1_pure : composite_insert_count_client_partial_solve_wit_1_pure.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_1 : composite_insert_count_client_partial_solve_wit_1.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_2_pure : composite_insert_count_client_partial_solve_wit_2_pure.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_2 : composite_insert_count_client_partial_solve_wit_2.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_3_pure : composite_insert_count_client_partial_solve_wit_3_pure.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_3 : composite_insert_count_client_partial_solve_wit_3.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_4 : composite_insert_count_client_partial_solve_wit_4.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_5_pure : composite_insert_count_client_partial_solve_wit_5_pure.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_5 : composite_insert_count_client_partial_solve_wit_5.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_6_pure : composite_insert_count_client_partial_solve_wit_6_pure.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_6 : composite_insert_count_client_partial_solve_wit_6.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_7 : composite_insert_count_client_partial_solve_wit_7.
Axiom proof_of_composite_insert_count_client_partial_solve_wit_8 : composite_insert_count_client_partial_solve_wit_8.

End VC_Correct.
