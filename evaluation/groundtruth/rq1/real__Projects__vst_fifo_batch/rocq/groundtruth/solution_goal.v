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
Require Import PVbench.Projects.vst_fifo_batch.rocq.spec_lib.
Require Import PVbench.Projects.vst_fifo_batch.rocq.helper_lib.
Local Open Scope sac.

(*----- Function fifo_new -----*)

Definition fifo_new_safety_wit_1 := 
forall (retval_tail: Z) (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)) ,
  ((&((retval)  # "fifo" ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((&((retval)  # "fifo" ->ₛ "tail")) # Ptr  |-> retval_tail)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_new_safety_wit_2 := 
forall (retval_tail: Z) (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)) ,
  ((&((retval)  # "fifo" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "fifo" ->ₛ "tail")) # Ptr  |-> retval_tail)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_new_return_wit_1 := 
(
forall (retval_tail: Z) (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)) ,
  ((&((retval)  # "fifo" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "fifo" ->ₛ "tail")) # Ptr  |-> 0)
|--
  (Fifo retval (@nil Z) (@nil Z) )
) \/
(
forall (retval_tail: Z) (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)) ,
  ((&((retval)  # "fifo" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "fifo" ->ₛ "tail")) # Ptr  |-> 0)
|--
  (Fifo retval (@nil Z) (@nil Z) )
).

Definition fifo_new_return_wit_1_split_goal_spatial := 
forall (retval_tail: Z) (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) (PreH3 : (retval_tail = 0)) ,
  ((&((retval)  # "fifo" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((retval)  # "fifo" ->ₛ "tail")) # Ptr  |-> 0)
|--
  (Fifo retval (@nil Z) (@nil Z) )
.

Definition fifo_new_partial_solve_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

(*----- Function make_elem -----*)

Definition make_elem_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (retval_next: Z) (retval_b: Z) (retval_a: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_a = 0)) (PreH3 : (retval_b = 0)) (PreH4 : (retval_next = 0)) ,
  ((&((retval)  # "elem" ->ₛ "a")) # Int  |-> a_pre)
  **  ((&((retval)  # "elem" ->ₛ "b")) # Int  |-> b_pre)
  **  ((&((retval)  # "elem" ->ₛ "next")) # Ptr  |-> retval_next)
|--
  (Element retval a_pre b_pre 0 )
) \/
(
forall (b_pre: Z) (a_pre: Z) (retval_next: Z) (retval_b: Z) (retval_a: Z) (retval: Z) (PreH1 : (b_pre <= INT_MAX)) (PreH2 : (a_pre <= INT_MAX)) (PreH3 : (b_pre >= INT_MIN)) (PreH4 : (a_pre >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_a = 0)) (PreH7 : (retval_b = 0)) (PreH8 : (retval_next = 0)) ,
  ((&((retval)  # "elem" ->ₛ "a")) # Int  |-> a_pre)
  **  ((&((retval)  # "elem" ->ₛ "b")) # Int  |-> b_pre)
  **  ((&((retval)  # "elem" ->ₛ "next")) # Ptr  |-> retval_next)
|--
  (Element retval a_pre b_pre 0 )
).

Definition make_elem_return_wit_1_split_goal_spatial := 
forall (b_pre: Z) (a_pre: Z) (retval_next: Z) (retval_b: Z) (retval_a: Z) (retval: Z) (PreH1 : (b_pre <= INT_MAX)) (PreH2 : (a_pre <= INT_MAX)) (PreH3 : (b_pre >= INT_MIN)) (PreH4 : (a_pre >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_a = 0)) (PreH7 : (retval_b = 0)) (PreH8 : (retval_next = 0)) ,
  ((&((retval)  # "elem" ->ₛ "a")) # Int  |-> a_pre)
  **  ((&((retval)  # "elem" ->ₛ "b")) # Int  |-> b_pre)
  **  ((&((retval)  # "elem" ->ₛ "next")) # Ptr  |-> retval_next)
|--
  (Element retval a_pre b_pre 0 )
.

Definition make_elem_partial_solve_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

(*----- Function fifo_put -----*)

Definition fifo_put_safety_wit_1 := 
forall (p_pre: Z) (q_pre: Z) (next: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) ,
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "h" ) )) # Ptr  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> next)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_put_safety_wit_2 := 
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) ,
  ((( &( "t" ) )) # Ptr  |->_)
  **  ((( &( "h" ) )) # Ptr  |-> head)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "p" ) )) # Ptr  |-> p_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_put_entail_wit_1 := 
(
forall (p_pre: Z) (q_pre: Z) (next: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Fifo q_pre xs ys )
  **  (Element p_pre a b next )
|--
  EX (tail: Z)  (head: Z) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> next)
) \/
(
forall (p_pre: Z) (q_pre: Z) (next: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Fifo q_pre xs ys )
  **  (Element p_pre a b next )
|--
  EX (tail: Z)  (head: Z) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> next)
).

Definition fifo_put_entail_wit_2 := 
(
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail_2: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail_2)
  **  (Contents head tail_2 xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  EX (tail: Z)  (q_head: Z)  (ay: (@list Z))  (vb: Z)  (ax: (@list Z))  (va: Z) ,
  “ (head <> 0) ” 
  &&  “ (xs = (app (ax) ((cons (va) ((@nil Z)))))) ” 
  &&  “ (ys = (app (ay) ((cons (vb) ((@nil Z)))))) ” 
  &&  “ (q_head = head) ”
  &&  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (PairSeg head tail ax ay )
  **  ((&((tail)  # "elem" ->ₛ "a")) # Int  |-> va)
  **  ((&((tail)  # "elem" ->ₛ "b")) # Int  |-> vb)
  **  ((&((tail)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
  **  (Element p_pre a b 0 )
) \/
(
forall (p_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail_2: Z) (PreH1 : (b <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (b >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (head <> 0)) ,
  (Contents head tail_2 xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  EX (ay: (@list Z))  (vb: Z)  (ax: (@list Z))  (va: Z) ,
  “ (head <> 0) ” 
  &&  “ (xs = (app (ax) ((cons (va) ((@nil Z)))))) ” 
  &&  “ (ys = (app (ay) ((cons (vb) ((@nil Z)))))) ”
  &&  (PairSeg head tail_2 ax ay )
  **  ((&((tail_2)  # "elem" ->ₛ "a")) # Int  |-> va)
  **  ((&((tail_2)  # "elem" ->ₛ "b")) # Int  |-> vb)
  **  ((&((tail_2)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
  **  (Element p_pre a b 0 )
).

Definition fifo_put_return_wit_1 := 
(
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> p_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
) \/
(
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (b <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (b >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> p_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
).

Definition fifo_put_return_wit_1_split_goal_spatial := 
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (b <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (b >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> p_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (Contents head tail xs ys )
  **  ((&((p_pre)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p_pre)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p_pre)  # "elem" ->ₛ "next")) # Ptr  |-> 0)
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
.

Definition fifo_put_return_wit_2 := 
(
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (tail: Z) (ax: (@list Z)) (ay: (@list Z)) (va: Z) (vb: Z) (h: Z) (q_head: Z) (PreH1 : (h <> 0)) (PreH2 : (xs = (app (ax) ((cons (va) ((@nil Z))))))) (PreH3 : (ys = (app (ay) ((cons (vb) ((@nil Z))))))) (PreH4 : (q_head = h)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (PairSeg h tail ax ay )
  **  ((&((tail)  # "elem" ->ₛ "a")) # Int  |-> va)
  **  ((&((tail)  # "elem" ->ₛ "b")) # Int  |-> vb)
  **  ((&((tail)  # "elem" ->ₛ "next")) # Ptr  |-> p_pre)
  **  (Element p_pre a b 0 )
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
) \/
(
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (tail: Z) (ax: (@list Z)) (ay: (@list Z)) (va: Z) (vb: Z) (h: Z) (q_head: Z) (PreH1 : (vb <= INT_MAX)) (PreH2 : (va <= INT_MAX)) (PreH3 : (vb >= INT_MIN)) (PreH4 : (va >= INT_MIN)) (PreH5 : (h <> 0)) (PreH6 : (xs = (app (ax) ((cons (va) ((@nil Z))))))) (PreH7 : (ys = (app (ay) ((cons (vb) ((@nil Z))))))) (PreH8 : (q_head = h)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (PairSeg h tail ax ay )
  **  ((&((tail)  # "elem" ->ₛ "a")) # Int  |-> va)
  **  ((&((tail)  # "elem" ->ₛ "b")) # Int  |-> vb)
  **  ((&((tail)  # "elem" ->ₛ "next")) # Ptr  |-> p_pre)
  **  (Element p_pre a b 0 )
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
).

Definition fifo_put_return_wit_2_split_goal_spatial := 
forall (p_pre: Z) (q_pre: Z) (b: Z) (a: Z) (ys: (@list Z)) (xs: (@list Z)) (tail: Z) (ax: (@list Z)) (ay: (@list Z)) (va: Z) (vb: Z) (h: Z) (q_head: Z) (PreH1 : (vb <= INT_MAX)) (PreH2 : (va <= INT_MAX)) (PreH3 : (vb >= INT_MIN)) (PreH4 : (va >= INT_MIN)) (PreH5 : (h <> 0)) (PreH6 : (xs = (app (ax) ((cons (va) ((@nil Z))))))) (PreH7 : (ys = (app (ay) ((cons (vb) ((@nil Z))))))) (PreH8 : (q_head = h)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> p_pre)
  **  (PairSeg h tail ax ay )
  **  ((&((tail)  # "elem" ->ₛ "a")) # Int  |-> va)
  **  ((&((tail)  # "elem" ->ₛ "b")) # Int  |-> vb)
  **  ((&((tail)  # "elem" ->ₛ "next")) # Ptr  |-> p_pre)
  **  (Element p_pre a b 0 )
|--
  (Fifo q_pre (app (xs) ((cons (a) ((@nil Z))))) (app (ys) ((cons (b) ((@nil Z))))) )
.

(*----- Function fifo_empty -----*)

Definition fifo_empty_safety_wit_1 := 
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) ,
  ((( &( "h" ) )) # Ptr  |-> head)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_empty_entail_wit_1 := 
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Fifo q_pre xs ys )
|--
  EX (tail: Z)  (head: Z) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
) \/
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Fifo q_pre xs ys )
|--
  EX (tail: Z)  (head: Z) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
).

Definition fifo_empty_return_wit_1 := 
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Fifo q_pre xs ys )
) \/
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Fifo q_pre xs ys )
).

Definition fifo_empty_return_wit_1_split_goal_1 := 
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 0 ) ”
.

Definition fifo_empty_return_wit_1_split_goal_spatial := 
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  (Fifo q_pre xs ys )
.

Definition fifo_empty_return_wit_2 := 
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Fifo q_pre xs ys )
) \/
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Fifo q_pre xs ys )
).

Definition fifo_empty_return_wit_2_split_goal_1 := 
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  “ (EmptyFlag xs 1 ) ”
.

Definition fifo_empty_return_wit_2_split_goal_spatial := 
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (head: Z) (tail: Z) (PreH1 : (head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  (Contents head tail xs ys )
|--
  (Fifo q_pre xs ys )
.

(*----- Function fifo_get -----*)

Definition fifo_get_entail_wit_1 := 
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (b: Z) (a: Z) ,
  (Fifo q_pre (cons (a) (xs)) (cons (b) (ys)) )
|--
  EX (next: Z)  (tail: Z)  (head: Z) ,
  “ (head <> 0) ”
  &&  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  ((&((head)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((head)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((head)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (Contents next tail xs ys )
) \/
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (b: Z) (a: Z) ,
  (Fifo q_pre (cons (a) (xs)) (cons (b) (ys)) )
|--
  EX (next: Z)  (tail: Z)  (head: Z) ,
  “ (head <> 0) ”
  &&  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  ((&((head)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((head)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((head)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (Contents next tail xs ys )
).

Definition fifo_get_return_wit_1 := 
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (b: Z) (a: Z) (head: Z) (tail: Z) (next_2: Z) (PreH1 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> next_2)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  ((&((head)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((head)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((head)  # "elem" ->ₛ "next")) # Ptr  |-> next_2)
  **  (Contents next_2 tail xs ys )
|--
  EX (next: Z) ,
  (Element head a b next )
  **  (Fifo q_pre xs ys )
) \/
(
forall (q_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (b: Z) (a: Z) (head: Z) (tail: Z) (next_2: Z) (PreH1 : (b <= INT_MAX)) (PreH2 : (a <= INT_MAX)) (PreH3 : (b >= INT_MIN)) (PreH4 : (a >= INT_MIN)) (PreH5 : (head <> 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> next_2)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
  **  ((&((head)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((head)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((head)  # "elem" ->ₛ "next")) # Ptr  |-> next_2)
  **  (Contents next_2 tail xs ys )
|--
  EX (next: Z) ,
  (Element head a b next )
  **  (Fifo q_pre xs ys )
).

(*----- Function fifo_dispose -----*)

Definition fifo_dispose_entail_wit_1 := 
(
forall (q_pre: Z) ,
  (Fifo q_pre (@nil Z) (@nil Z) )
|--
  EX (tail: Z)  (q_head: Z) ,
  “ (q_head = 0) ”
  &&  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
) \/
(
forall (q_pre: Z) ,
  (Fifo q_pre (@nil Z) (@nil Z) )
|--
  EX (tail: Z) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> 0)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
).

Definition fifo_dispose_return_wit_1 := 
forall (q_head: Z) (PreH1 : (q_head = 0)) ,
  TT && emp 
|--
  TT && emp 
.

Definition fifo_dispose_partial_solve_wit_1 := 
forall (q_pre: Z) (tail: Z) (q_head: Z) (PreH1 : (q_head = 0)) ,
  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
|--
  “ (q_head = 0) ”
  &&  ((&((q_pre)  # "fifo" ->ₛ "head")) # Ptr  |-> q_head)
  **  ((&((q_pre)  # "fifo" ->ₛ "tail")) # Ptr  |-> tail)
.

(*----- Function fifo_fill -----*)

Definition fifo_fill_safety_wit_1 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Fifo q_pre initial_x initial_y )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_fill_safety_wit_2 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (retval: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i_2 = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app ((app (initial_x) ((sublist (0) (i) (xs))))) ((cons ((Znth i xs 0)) ((@nil Z))))) (app ((app (initial_y) ((sublist (0) (i) (ys))))) ((cons ((Znth i ys 0)) ((@nil Z))))) )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fifo_fill_entail_wit_1 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre initial_x initial_y )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (Fifo q_pre (app (initial_x) ((sublist (0) (0) (xs)))) (app (initial_y) ((sublist (0) (0) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre initial_x initial_y )
|--
  (Fifo q_pre (app (initial_x) ((sublist (0) (0) (xs)))) (app (initial_y) ((sublist (0) (0) (ys)))) )
).

Definition fifo_fill_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre initial_x initial_y )
|--
  (Fifo q_pre (app (initial_x) ((sublist (0) (0) (xs)))) (app (initial_y) ((sublist (0) (0) (ys)))) )
.

Definition fifo_fill_entail_wit_2 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app (initial_x) ((sublist (0) (i) (xs)))) (app (initial_y) ((sublist (0) (i) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (Fifo q_pre (app (initial_x) ((sublist (0) (i) (xs)))) (app (initial_y) ((sublist (0) (i) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
.

Definition fifo_fill_entail_wit_3 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app ((app (initial_x) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) (app ((app (initial_y) ((sublist (0) (i_2) (ys))))) ((cons ((Znth i_2 ys 0)) ((@nil Z))))) )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
|--
  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (Fifo q_pre (app (initial_x) ((sublist (0) ((i_2 + 1 )) (xs)))) (app (initial_y) ((sublist (0) ((i_2 + 1 )) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app ((app (initial_x) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) (app ((app (initial_y) ((sublist (0) (i_2) (ys))))) ((cons ((Znth i_2 ys 0)) ((@nil Z))))) )
|--
  (Fifo q_pre (app (initial_x) ((sublist (0) ((i_2 + 1 )) (xs)))) (app (initial_y) ((sublist (0) ((i_2 + 1 )) (ys)))) )
).

Definition fifo_fill_entail_wit_3_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app ((app (initial_x) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) (app ((app (initial_y) ((sublist (0) (i_2) (ys))))) ((cons ((Znth i_2 ys 0)) ((@nil Z))))) )
|--
  (Fifo q_pre (app (initial_x) ((sublist (0) ((i_2 + 1 )) (xs)))) (app (initial_y) ((sublist (0) ((i_2 + 1 )) (ys)))) )
.

Definition fifo_fill_return_wit_1 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  (Fifo q_pre (app (initial_x) (xs)) (app (initial_y) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
|--
  (Fifo q_pre (app (initial_x) (xs)) (app (initial_y) (ys)) )
).

Definition fifo_fill_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
|--
  (Fifo q_pre (app (initial_x) (xs)) (app (initial_y) (ys)) )
.

Definition fifo_fill_partial_solve_wit_1 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (((first_pre + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 xs 0))
  **  (IntArray.missing_i first_pre i_2 0 n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
  **  (IntArray.full second_pre n_pre ys )
.

Definition fifo_fill_partial_solve_wit_2 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (IntArray.full first_pre n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (((second_pre + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 ys 0))
  **  (IntArray.missing_i second_pre i_2 0 n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
.

Definition fifo_fill_partial_solve_wit_3 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
.

Definition fifo_fill_partial_solve_wit_4 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (initial_y: (@list Z)) (initial_x: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (retval: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 10000)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : ((Zlength (ys)) = n_pre)) (PreH8 : (i = 0)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : ((Zlength (xs)) = n_pre)) (PreH12 : ((Zlength (ys)) = n_pre)) ,
  (Element retval (Znth i_2 xs 0) (Znth i_2 ys 0) 0 )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
  **  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
  &&  (Fifo q_pre (app (initial_x) ((sublist (0) (i_2) (xs)))) (app (initial_y) ((sublist (0) (i_2) (ys)))) )
  **  (Element retval (Znth i_2 xs 0) (Znth i_2 ys 0) 0 )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full first_pre n_pre xs )
.

(*----- Function fifo_drain -----*)

Definition fifo_drain_safety_wit_1 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Fifo q_pre xs ys )
  **  (IntArray.full first_pre n_pre old_first )
  **  (IntArray.full second_pre n_pre old_second )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fifo_drain_safety_wit_2 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (ax: (@list Z)) (ay: (@list Z)) (rx: (@list Z)) (ry: (@list Z)) (i: Z) (p: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) ((cons (a) (rx)))))) (PreH10 : (ys = (app (ay) ((cons (b) (ry)))))) (PreH11 : ((Zlength (ax)) = i)) (PreH12 : ((Zlength (ay)) = i)) ,
  (IntArray.full second_pre n_pre (replace_Znth (i) (b) ((app (ay) ((sublist (i) (n_pre) (old_second)))))) )
  **  (IntArray.full first_pre n_pre (replace_Znth (i) (a) ((app (ax) ((sublist (i) (n_pre) (old_first)))))) )
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Fifo q_pre rx ry )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fifo_drain_entail_wit_1 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (Fifo q_pre xs ys )
  **  (IntArray.full first_pre n_pre old_first )
  **  (IntArray.full second_pre n_pre old_second )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (ys = (app ((@nil Z)) (ys))) ”
  &&  (Fifo q_pre xs ys )
  **  (IntArray.full first_pre n_pre (app ((@nil Z)) ((sublist (0) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app ((@nil Z)) ((sublist (0) (n_pre) (old_second)))) )
) \/
(
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  TT && emp 
|--
  “ (ys = (app ((@nil Z)) (ys))) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (old_first = (app ((@nil Z)) ((sublist (0) (n_pre) (old_first))))) ” 
  &&  “ (old_second = (app ((@nil Z)) ((sublist (0) (n_pre) (old_second))))) ”
  &&  emp
).

Definition fifo_drain_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (ys = (app ((@nil Z)) (ys)))
.

Definition fifo_drain_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (xs = (app ((@nil Z)) (xs)))
.

Definition fifo_drain_entail_wit_1_split_goal_3 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (old_first = (app ((@nil Z)) ((sublist (0) (n_pre) (old_first)))))
.

Definition fifo_drain_entail_wit_1_split_goal_4 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (old_second = (app ((@nil Z)) ((sublist (0) (n_pre) (old_second)))))
.

Definition fifo_drain_entail_wit_2 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) (PreH8 : (xs = (app ((@nil Z)) (xs)))) (PreH9 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre xs ys )
  **  (IntArray.full first_pre n_pre (app ((@nil Z)) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app ((@nil Z)) ((sublist (i) (n_pre) (old_second)))) )
|--
  EX (ay: (@list Z))  (ry: (@list Z))  (ax: (@list Z))  (rx: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) (rx))) ” 
  &&  “ (ys = (app (ay) (ry))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (ys = (app ((@nil Z)) (ys))) ”
  &&  (Fifo q_pre rx ry )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
) \/
(
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) (PreH8 : (xs = (app ((@nil Z)) (xs)))) (PreH9 : (ys = (app ((@nil Z)) (ys)))) ,
  TT && emp 
|--
  EX (ay: (@list Z))  (ax: (@list Z)) ,
  “ ((app ((@nil Z)) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old_second)))) = (app (ay) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old_second))))) ” 
  &&  “ ((app ((@nil Z)) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old_first)))) = (app (ax) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old_first))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((app ((@nil Z)) (xs)) = (app (ax) ((app ((@nil Z)) (xs))))) ” 
  &&  “ ((app ((@nil Z)) (ys)) = (app (ay) ((app ((@nil Z)) (ys))))) ” 
  &&  “ ((Zlength (ax)) = 0) ” 
  &&  “ ((Zlength (ay)) = 0) ”
  &&  emp
).

Definition fifo_drain_entail_wit_3 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay_2: (@list Z)) (ry_2: (@list Z)) (ax_2: (@list Z)) (rx_2: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag rx_2 retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax_2) (rx_2)))) (PreH12 : (ys = (app (ay_2) (ry_2)))) (PreH13 : ((Zlength (ax_2)) = i)) (PreH14 : ((Zlength (ay_2)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx_2 ry_2 )
  **  (IntArray.full first_pre n_pre (app (ax_2) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay_2) ((sublist (i) (n_pre) (old_second)))) )
|--
  EX (ay: (@list Z))  (b: Z)  (ry: (@list Z))  (ax: (@list Z))  (a: Z)  (rx: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (Fifo q_pre (cons (a) (rx)) (cons (b) (ry)) )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
) \/
(
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay_2: (@list Z)) (ry_2: (@list Z)) (ax_2: (@list Z)) (rx_2: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag rx_2 retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax_2) (rx_2)))) (PreH12 : (ys = (app (ay_2) (ry_2)))) (PreH13 : ((Zlength (ax_2)) = i)) (PreH14 : ((Zlength (ay_2)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx_2 ry_2 )
|--
  EX (ay: (@list Z))  (b: Z)  (ry: (@list Z))  (ax: (@list Z))  (a: Z)  (rx: (@list Z)) ,
  “ ((app (ay_2) ((sublist (i) (n_pre) (old_second)))) = (app (ay) ((sublist (i) (n_pre) (old_second))))) ” 
  &&  “ ((app (ax_2) ((sublist (i) (n_pre) (old_first)))) = (app (ax) ((sublist (i) (n_pre) (old_first))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (Fifo q_pre (cons (a) (rx)) (cons (b) (ry)) )
).

Definition fifo_drain_entail_wit_4 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (ax_2: (@list Z)) (ay_2: (@list Z)) (a_2: Z) (b_2: Z) (rx_2: (@list Z)) (ry_2: (@list Z)) (i: Z) (next_2: Z) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax_2) ((cons (a_2) (rx_2)))))) (PreH10 : (ys = (app (ay_2) ((cons (b_2) (ry_2)))))) (PreH11 : ((Zlength (ax_2)) = i)) (PreH12 : ((Zlength (ay_2)) = i)) ,
  (Element retval a_2 b_2 next_2 )
  **  (Fifo q_pre rx_2 ry_2 )
  **  (IntArray.full first_pre n_pre (app (ax_2) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay_2) ((sublist (i) (n_pre) (old_second)))) )
|--
  EX (next: Z)  (ay: (@list Z))  (b: Z)  (ry: (@list Z))  (ax: (@list Z))  (a: Z)  (rx: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (Fifo q_pre rx ry )
  **  ((&((retval)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((retval)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((retval)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
) \/
(
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (ax_2: (@list Z)) (ay_2: (@list Z)) (a_2: Z) (b_2: Z) (rx_2: (@list Z)) (ry_2: (@list Z)) (i: Z) (next_2: Z) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax_2) ((cons (a_2) (rx_2)))))) (PreH10 : (ys = (app (ay_2) ((cons (b_2) (ry_2)))))) (PreH11 : ((Zlength (ax_2)) = i)) (PreH12 : ((Zlength (ay_2)) = i)) ,
  (Element retval a_2 b_2 next_2 )
  **  (Fifo q_pre rx_2 ry_2 )
|--
  EX (next: Z)  (ay: (@list Z))  (b: Z)  (ry: (@list Z))  (ax: (@list Z))  (a: Z)  (rx: (@list Z)) ,
  “ ((app (ay_2) ((sublist (i) (n_pre) (old_second)))) = (app (ay) ((sublist (i) (n_pre) (old_second))))) ” 
  &&  “ ((app (ax_2) ((sublist (i) (n_pre) (old_first)))) = (app (ax) ((sublist (i) (n_pre) (old_first))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (Fifo q_pre rx ry )
  **  ((&((retval)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((retval)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((retval)  # "elem" ->ₛ "next")) # Ptr  |-> next)
).

Definition fifo_drain_entail_wit_5 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (ax_2: (@list Z)) (ay_2: (@list Z)) (rx_2: (@list Z)) (ry_2: (@list Z)) (i_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax_2) ((cons (a) (rx_2)))))) (PreH10 : (ys = (app (ay_2) ((cons (b) (ry_2)))))) (PreH11 : ((Zlength (ax_2)) = i_2)) (PreH12 : ((Zlength (ay_2)) = i_2)) ,
  (IntArray.full second_pre n_pre (replace_Znth (i_2) (b) ((app (ay_2) ((sublist (i_2) (n_pre) (old_second)))))) )
  **  (IntArray.full first_pre n_pre (replace_Znth (i_2) (a) ((app (ax_2) ((sublist (i_2) (n_pre) (old_first)))))) )
  **  (Fifo q_pre rx_2 ry_2 )
|--
  EX (ay: (@list Z))  (ry: (@list Z))  (ax: (@list Z))  (rx: (@list Z))  (i: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) (rx))) ” 
  &&  “ (ys = (app (ay) (ry))) ” 
  &&  “ ((Zlength (ax)) = (i_2 + 1 )) ” 
  &&  “ ((Zlength (ay)) = (i_2 + 1 )) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (ys = (app ((@nil Z)) (ys))) ”
  &&  (Fifo q_pre rx ry )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist ((i_2 + 1 )) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist ((i_2 + 1 )) (n_pre) (old_second)))) )
) \/
(
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (ax_2: (@list Z)) (ay_2: (@list Z)) (rx_2: (@list Z)) (ry_2: (@list Z)) (i_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax_2) ((cons (a) (rx_2)))))) (PreH10 : (ys = (app (ay_2) ((cons (b) (ry_2)))))) (PreH11 : ((Zlength (ax_2)) = i_2)) (PreH12 : ((Zlength (ay_2)) = i_2)) ,
  TT && emp 
|--
  EX (ay: (@list Z))  (ax: (@list Z)) ,
  “ ((replace_Znth ((Zlength (ax_2))) (a) ((app (ax_2) ((sublist ((Zlength (ax_2))) ((Zlength ((app (ax_2) ((cons (a) (rx_2))))))) (old_first)))))) = (app (ax) ((sublist (((Zlength (ax_2)) + 1 )) ((Zlength ((app (ax_2) ((cons (a) (rx_2))))))) (old_first))))) ” 
  &&  “ ((replace_Znth ((Zlength (ax_2))) (b) ((app (ay_2) ((sublist ((Zlength (ax_2))) ((Zlength ((app (ax_2) ((cons (a) (rx_2))))))) (old_second)))))) = (app (ay) ((sublist (((Zlength (ax_2)) + 1 )) ((Zlength ((app (ax_2) ((cons (a) (rx_2))))))) (old_second))))) ” 
  &&  “ (0 <= ((Zlength (ax_2)) + 1 )) ” 
  &&  “ (((Zlength (ax_2)) + 1 ) <= (Zlength ((app (ax_2) ((cons (a) (rx_2))))))) ” 
  &&  “ ((app (ax_2) ((cons (a) (rx_2)))) = (app (ax) (rx_2))) ” 
  &&  “ ((app (ay_2) ((cons (b) (ry_2)))) = (app (ay) (ry_2))) ” 
  &&  “ ((Zlength (ax)) = ((Zlength (ax_2)) + 1 )) ” 
  &&  “ ((Zlength (ay)) = ((Zlength (ax_2)) + 1 )) ” 
  &&  “ ((app (ax_2) ((cons (a) (rx_2)))) = (app ((@nil Z)) ((app (ax_2) ((cons (a) (rx_2))))))) ” 
  &&  “ ((app (ay_2) ((cons (b) (ry_2)))) = (app ((@nil Z)) ((app (ay_2) ((cons (b) (ry_2))))))) ”
  &&  emp
).

Definition fifo_drain_return_wit_1 := 
(
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
|--
  “ (i = n_pre) ”
  &&  (Fifo q_pre (@nil Z) (@nil Z) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
) \/
(
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
|--
  “ (i = n_pre) ” 
  &&  “ ((app (ax) ((sublist (i) (n_pre) (old_first)))) = xs) ” 
  &&  “ ((app (ay) ((sublist (i) (n_pre) (old_second)))) = ys) ”
  &&  (Fifo q_pre (@nil Z) (@nil Z) )
).

Definition fifo_drain_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
|--
  “ (i = n_pre) ”
.

Definition fifo_drain_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
|--
  “ ((app (ax) ((sublist (i) (n_pre) (old_first)))) = xs) ”
.

Definition fifo_drain_return_wit_1_split_goal_3 := 
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
|--
  “ ((app (ay) ((sublist (i) (n_pre) (old_second)))) = ys) ”
.

Definition fifo_drain_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i_2: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag rx retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : ((Zlength (xs)) = n_pre)) (PreH8 : ((Zlength (ys)) = n_pre)) (PreH9 : ((Zlength (old_first)) = n_pre)) (PreH10 : ((Zlength (old_second)) = n_pre)) (PreH11 : (xs = (app (ax) (rx)))) (PreH12 : (ys = (app (ay) (ry)))) (PreH13 : ((Zlength (ax)) = i)) (PreH14 : ((Zlength (ay)) = i)) (PreH15 : (i_2 = 0)) (PreH16 : (0 <= n_pre)) (PreH17 : (n_pre <= 10000)) (PreH18 : ((Zlength (xs)) = n_pre)) (PreH19 : ((Zlength (ys)) = n_pre)) (PreH20 : ((Zlength (old_first)) = n_pre)) (PreH21 : ((Zlength (old_second)) = n_pre)) (PreH22 : (xs = (app ((@nil Z)) (xs)))) (PreH23 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
|--
  (Fifo q_pre (@nil Z) (@nil Z) )
.

Definition fifo_drain_partial_solve_wit_1 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (i: Z) (ay: (@list Z)) (ry: (@list Z)) (ax: (@list Z)) (rx: (@list Z)) (i_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 <= n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) (rx)))) (PreH10 : (ys = (app (ay) (ry)))) (PreH11 : ((Zlength (ax)) = i_2)) (PreH12 : ((Zlength (ay)) = i_2)) (PreH13 : (i = 0)) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre <= 10000)) (PreH16 : ((Zlength (xs)) = n_pre)) (PreH17 : ((Zlength (ys)) = n_pre)) (PreH18 : ((Zlength (old_first)) = n_pre)) (PreH19 : ((Zlength (old_second)) = n_pre)) (PreH20 : (xs = (app ((@nil Z)) (xs)))) (PreH21 : (ys = (app ((@nil Z)) (ys)))) ,
  (Fifo q_pre rx ry )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i_2) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i_2) (n_pre) (old_second)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) (rx))) ” 
  &&  “ (ys = (app (ay) (ry))) ” 
  &&  “ ((Zlength (ax)) = i_2) ” 
  &&  “ ((Zlength (ay)) = i_2) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (ys = (app ((@nil Z)) (ys))) ”
  &&  (Fifo q_pre rx ry )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i_2) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i_2) (n_pre) (old_second)))) )
.

Definition fifo_drain_partial_solve_wit_2 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (ax: (@list Z)) (ay: (@list Z)) (a: Z) (b: Z) (rx: (@list Z)) (ry: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) ((cons (a) (rx)))))) (PreH10 : (ys = (app (ay) ((cons (b) (ry)))))) (PreH11 : ((Zlength (ax)) = i)) (PreH12 : ((Zlength (ay)) = i)) ,
  (Fifo q_pre (cons (a) (rx)) (cons (b) (ry)) )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (Fifo q_pre (cons (a) (rx)) (cons (b) (ry)) )
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
.

Definition fifo_drain_partial_solve_wit_3 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (next: Z) (ax: (@list Z)) (ay: (@list Z)) (rx: (@list Z)) (ry: (@list Z)) (i: Z) (p: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) ((cons (a) (rx)))))) (PreH10 : (ys = (app (ay) ((cons (b) (ry)))))) (PreH11 : ((Zlength (ax)) = i)) (PreH12 : ((Zlength (ay)) = i)) ,
  (Fifo q_pre rx ry )
  **  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (IntArray.full first_pre n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (((first_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i first_pre i 0 n_pre (app (ax) ((sublist (i) (n_pre) (old_first)))) )
  **  (Fifo q_pre rx ry )
  **  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
.

Definition fifo_drain_partial_solve_wit_4 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (next: Z) (ax: (@list Z)) (ay: (@list Z)) (rx: (@list Z)) (ry: (@list Z)) (i: Z) (p: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) ((cons (a) (rx)))))) (PreH10 : (ys = (app (ay) ((cons (b) (ry)))))) (PreH11 : ((Zlength (ax)) = i)) (PreH12 : ((Zlength (ay)) = i)) ,
  (IntArray.full first_pre n_pre (replace_Znth (i) (a) ((app (ax) ((sublist (i) (n_pre) (old_first)))))) )
  **  (Fifo q_pre rx ry )
  **  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (IntArray.full second_pre n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  (((second_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i second_pre i 0 n_pre (app (ay) ((sublist (i) (n_pre) (old_second)))) )
  **  (IntArray.full first_pre n_pre (replace_Znth (i) (a) ((app (ax) ((sublist (i) (n_pre) (old_first)))))) )
  **  (Fifo q_pre rx ry )
  **  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
.

Definition fifo_drain_partial_solve_wit_5 := 
forall (n_pre: Z) (second_pre: Z) (first_pre: Z) (q_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (a: Z) (b: Z) (next: Z) (ax: (@list Z)) (ay: (@list Z)) (rx: (@list Z)) (ry: (@list Z)) (i: Z) (p: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (0 <= i)) (PreH4 : (i < n_pre)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) (PreH9 : (xs = (app (ax) ((cons (a) (rx)))))) (PreH10 : (ys = (app (ay) ((cons (b) (ry)))))) (PreH11 : ((Zlength (ax)) = i)) (PreH12 : ((Zlength (ay)) = i)) ,
  (IntArray.full second_pre n_pre (replace_Znth (i) (b) ((app (ay) ((sublist (i) (n_pre) (old_second)))))) )
  **  (IntArray.full first_pre n_pre (replace_Znth (i) (a) ((app (ax) ((sublist (i) (n_pre) (old_first)))))) )
  **  (Fifo q_pre rx ry )
  **  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ (xs = (app (ax) ((cons (a) (rx))))) ” 
  &&  “ (ys = (app (ay) ((cons (b) (ry))))) ” 
  &&  “ ((Zlength (ax)) = i) ” 
  &&  “ ((Zlength (ay)) = i) ”
  &&  ((&((p)  # "elem" ->ₛ "a")) # Int  |-> a)
  **  ((&((p)  # "elem" ->ₛ "b")) # Int  |-> b)
  **  ((&((p)  # "elem" ->ₛ "next")) # Ptr  |-> next)
  **  (IntArray.full second_pre n_pre (replace_Znth (i) (b) ((app (ay) ((sublist (i) (n_pre) (old_second)))))) )
  **  (IntArray.full first_pre n_pre (replace_Znth (i) (a) ((app (ax) ((sublist (i) (n_pre) (old_first)))))) )
  **  (Fifo q_pre rx ry )
.

(*----- Function fifo_batch_client -----*)

Definition fifo_batch_client_return_wit_1 := 
(
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) ,
  (IntArray.full out_first_pre n_pre (app ((@nil Z)) (xs)) )
  **  (IntArray.full out_second_pre n_pre (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (retval = n_pre) ”
  &&  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre xs )
  **  (IntArray.full out_second_pre n_pre ys )
) \/
(
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) ,
  TT && emp 
|--
  “ ((app ((@nil Z)) (xs)) = xs) ” 
  &&  “ ((app ((@nil Z)) (ys)) = ys) ”
  &&  emp
).

Definition fifo_batch_client_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) ,
  ((app ((@nil Z)) (xs)) = xs)
.

Definition fifo_batch_client_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) ,
  ((app ((@nil Z)) (ys)) = ys)
.

Definition fifo_batch_client_partial_solve_wit_1 := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ”
  &&  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
.

Definition fifo_batch_client_partial_solve_wit_2_pure := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (Fifo retval (@nil Z) (@nil Z) )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out_first" ) )) # Ptr  |-> out_first_pre)
  **  ((( &( "out_second" ) )) # Ptr  |-> out_second_pre)
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ”
.

Definition fifo_batch_client_partial_solve_wit_2_aux := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (Fifo retval (@nil Z) (@nil Z) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ”
  &&  (Fifo retval (@nil Z) (@nil Z) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
.

Definition fifo_batch_client_partial_solve_wit_2 := fifo_batch_client_partial_solve_wit_2_pure -> fifo_batch_client_partial_solve_wit_2_aux.

Definition fifo_batch_client_partial_solve_wit_3_pure := 
(
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out_first" ) )) # Ptr  |-> out_first_pre)
  **  ((( &( "out_second" ) )) # Ptr  |-> out_second_pre)
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ ((Zlength ((app ((@nil Z)) (ys)))) = n_pre) ” 
  &&  “ ((Zlength ((app ((@nil Z)) (xs)))) = n_pre) ”
) \/
(
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out_first" ) )) # Ptr  |-> out_first_pre)
  **  ((( &( "out_second" ) )) # Ptr  |-> out_second_pre)
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ ((Zlength ((app ((@nil Z)) (xs)))) = n_pre) ” 
  &&  “ ((Zlength ((app ((@nil Z)) (ys)))) = n_pre) ”
).

Definition fifo_batch_client_partial_solve_wit_3_pure_split_goal_1 := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out_first" ) )) # Ptr  |-> out_first_pre)
  **  ((( &( "out_second" ) )) # Ptr  |-> out_second_pre)
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ ((Zlength ((app ((@nil Z)) (xs)))) = n_pre) ”
.

Definition fifo_batch_client_partial_solve_wit_3_pure_split_goal_2 := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (n_pre <= INT_MAX)) (PreH2 : (n_pre >= INT_MIN)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = n_pre)) (PreH7 : ((Zlength (old_first)) = n_pre)) (PreH8 : ((Zlength (old_second)) = n_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "first" ) )) # Ptr  |-> first_pre)
  **  ((( &( "second" ) )) # Ptr  |-> second_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out_first" ) )) # Ptr  |-> out_first_pre)
  **  ((( &( "out_second" ) )) # Ptr  |-> out_second_pre)
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ ((Zlength ((app ((@nil Z)) (ys)))) = n_pre) ”
.

Definition fifo_batch_client_partial_solve_wit_3_aux := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (ys)) = n_pre)) (PreH5 : ((Zlength (old_first)) = n_pre)) (PreH6 : ((Zlength (old_second)) = n_pre)) ,
  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ” 
  &&  “ ((Zlength ((app ((@nil Z)) (ys)))) = n_pre) ” 
  &&  “ ((Zlength ((app ((@nil Z)) (xs)))) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ”
  &&  (Fifo retval (app ((@nil Z)) (xs)) (app ((@nil Z)) (ys)) )
  **  (IntArray.full out_first_pre n_pre old_first )
  **  (IntArray.full out_second_pre n_pre old_second )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
.

Definition fifo_batch_client_partial_solve_wit_3 := fifo_batch_client_partial_solve_wit_3_pure -> fifo_batch_client_partial_solve_wit_3_aux.

Definition fifo_batch_client_partial_solve_wit_4 := 
forall (out_second_pre: Z) (out_first_pre: Z) (n_pre: Z) (second_pre: Z) (first_pre: Z) (old_second: (@list Z)) (old_first: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = n_pre)) (PreH6 : ((Zlength (old_first)) = n_pre)) (PreH7 : ((Zlength (old_second)) = n_pre)) ,
  (Fifo retval (@nil Z) (@nil Z) )
  **  (IntArray.full out_first_pre n_pre (app ((@nil Z)) (xs)) )
  **  (IntArray.full out_second_pre n_pre (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
|--
  “ (retval_2 = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = n_pre) ” 
  &&  “ ((Zlength (old_first)) = n_pre) ” 
  &&  “ ((Zlength (old_second)) = n_pre) ”
  &&  (Fifo retval (@nil Z) (@nil Z) )
  **  (IntArray.full out_first_pre n_pre (app ((@nil Z)) (xs)) )
  **  (IntArray.full out_second_pre n_pre (app ((@nil Z)) (ys)) )
  **  (IntArray.full first_pre n_pre xs )
  **  (IntArray.full second_pre n_pre ys )
.

Module Type VC_Correct.


Axiom proof_of_fifo_new_safety_wit_1 : fifo_new_safety_wit_1.
Axiom proof_of_fifo_new_safety_wit_2 : fifo_new_safety_wit_2.
Axiom proof_of_fifo_new_return_wit_1 : fifo_new_return_wit_1.
Axiom proof_of_fifo_new_partial_solve_wit_1 : fifo_new_partial_solve_wit_1.
Axiom proof_of_make_elem_return_wit_1 : make_elem_return_wit_1.
Axiom proof_of_make_elem_partial_solve_wit_1 : make_elem_partial_solve_wit_1.
Axiom proof_of_fifo_put_safety_wit_1 : fifo_put_safety_wit_1.
Axiom proof_of_fifo_put_safety_wit_2 : fifo_put_safety_wit_2.
Axiom proof_of_fifo_put_entail_wit_1 : fifo_put_entail_wit_1.
Axiom proof_of_fifo_put_entail_wit_2 : fifo_put_entail_wit_2.
Axiom proof_of_fifo_put_return_wit_1 : fifo_put_return_wit_1.
Axiom proof_of_fifo_put_return_wit_2 : fifo_put_return_wit_2.
Axiom proof_of_fifo_empty_safety_wit_1 : fifo_empty_safety_wit_1.
Axiom proof_of_fifo_empty_entail_wit_1 : fifo_empty_entail_wit_1.
Axiom proof_of_fifo_empty_return_wit_1 : fifo_empty_return_wit_1.
Axiom proof_of_fifo_empty_return_wit_2 : fifo_empty_return_wit_2.
Axiom proof_of_fifo_get_entail_wit_1 : fifo_get_entail_wit_1.
Axiom proof_of_fifo_get_return_wit_1 : fifo_get_return_wit_1.
Axiom proof_of_fifo_dispose_entail_wit_1 : fifo_dispose_entail_wit_1.
Axiom proof_of_fifo_dispose_return_wit_1 : fifo_dispose_return_wit_1.
Axiom proof_of_fifo_dispose_partial_solve_wit_1 : fifo_dispose_partial_solve_wit_1.
Axiom proof_of_fifo_fill_safety_wit_1 : fifo_fill_safety_wit_1.
Axiom proof_of_fifo_fill_safety_wit_2 : fifo_fill_safety_wit_2.
Axiom proof_of_fifo_fill_entail_wit_1 : fifo_fill_entail_wit_1.
Axiom proof_of_fifo_fill_entail_wit_2 : fifo_fill_entail_wit_2.
Axiom proof_of_fifo_fill_entail_wit_3 : fifo_fill_entail_wit_3.
Axiom proof_of_fifo_fill_return_wit_1 : fifo_fill_return_wit_1.
Axiom proof_of_fifo_fill_partial_solve_wit_1 : fifo_fill_partial_solve_wit_1.
Axiom proof_of_fifo_fill_partial_solve_wit_2 : fifo_fill_partial_solve_wit_2.
Axiom proof_of_fifo_fill_partial_solve_wit_3 : fifo_fill_partial_solve_wit_3.
Axiom proof_of_fifo_fill_partial_solve_wit_4 : fifo_fill_partial_solve_wit_4.
Axiom proof_of_fifo_drain_safety_wit_1 : fifo_drain_safety_wit_1.
Axiom proof_of_fifo_drain_safety_wit_2 : fifo_drain_safety_wit_2.
Axiom proof_of_fifo_drain_entail_wit_1 : fifo_drain_entail_wit_1.
Axiom proof_of_fifo_drain_entail_wit_2 : fifo_drain_entail_wit_2.
Axiom proof_of_fifo_drain_entail_wit_3 : fifo_drain_entail_wit_3.
Axiom proof_of_fifo_drain_entail_wit_4 : fifo_drain_entail_wit_4.
Axiom proof_of_fifo_drain_entail_wit_5 : fifo_drain_entail_wit_5.
Axiom proof_of_fifo_drain_return_wit_1 : fifo_drain_return_wit_1.
Axiom proof_of_fifo_drain_partial_solve_wit_1 : fifo_drain_partial_solve_wit_1.
Axiom proof_of_fifo_drain_partial_solve_wit_2 : fifo_drain_partial_solve_wit_2.
Axiom proof_of_fifo_drain_partial_solve_wit_3 : fifo_drain_partial_solve_wit_3.
Axiom proof_of_fifo_drain_partial_solve_wit_4 : fifo_drain_partial_solve_wit_4.
Axiom proof_of_fifo_drain_partial_solve_wit_5 : fifo_drain_partial_solve_wit_5.
Axiom proof_of_fifo_batch_client_return_wit_1 : fifo_batch_client_return_wit_1.
Axiom proof_of_fifo_batch_client_partial_solve_wit_1 : fifo_batch_client_partial_solve_wit_1.
Axiom proof_of_fifo_batch_client_partial_solve_wit_2_pure : fifo_batch_client_partial_solve_wit_2_pure.
Axiom proof_of_fifo_batch_client_partial_solve_wit_2 : fifo_batch_client_partial_solve_wit_2.
Axiom proof_of_fifo_batch_client_partial_solve_wit_3_pure : fifo_batch_client_partial_solve_wit_3_pure.
Axiom proof_of_fifo_batch_client_partial_solve_wit_3 : fifo_batch_client_partial_solve_wit_3.
Axiom proof_of_fifo_batch_client_partial_solve_wit_4 : fifo_batch_client_partial_solve_wit_4.

End VC_Correct.
