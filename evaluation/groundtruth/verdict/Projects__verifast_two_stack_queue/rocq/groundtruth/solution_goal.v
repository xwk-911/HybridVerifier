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
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import PVbench.Projects.verifast_two_stack_queue.rocq.helper_lib.
Require Import PVbench.Projects.verifast_two_stack_queue.rocq.spec_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function stack_create -----*)

Definition stack_create_safety_wit_1 := 
forall (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) ,
  ((&((retval)  # "stack" ->ₛ "head")) # Ptr  |-> retval_head)
  **  ((( &( "stack" ) )) # Ptr  |-> retval)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stack_create_return_wit_1 := 
(
forall (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) ,
  ((&((retval)  # "stack" ->ₛ "head")) # Ptr  |-> 0)
|--
  (Stack retval (@nil Z) )
) \/
(
forall (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) ,
  ((&((retval)  # "stack" ->ₛ "head")) # Ptr  |-> 0)
|--
  (Stack retval (@nil Z) )
).

Definition stack_create_return_wit_1_split_goal_spatial := 
forall (retval_head: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_head = 0)) ,
  ((&((retval)  # "stack" ->ₛ "head")) # Ptr  |-> 0)
|--
  (Stack retval (@nil Z) )
.

Definition stack_create_partial_solve_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

(*----- Function stack_push -----*)

Definition stack_push_entail_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
).

Definition stack_push_return_wit_1 := 
(
forall (value_pre: Z) (stack_pre: Z) (xs: (@list Z)) (head: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_data = 0)) (PreH3 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> head)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> retval)
  **  (sll head xs )
|--
  (Stack stack_pre (cons (value_pre) (xs)) )
) \/
(
forall (value_pre: Z) (stack_pre: Z) (xs: (@list Z)) (head: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (value_pre <= INT_MAX)) (PreH2 : (value_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_data = 0)) (PreH5 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> head)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> retval)
  **  (sll head xs )
|--
  (Stack stack_pre (cons (value_pre) (xs)) )
).

Definition stack_push_return_wit_1_split_goal_spatial := 
forall (value_pre: Z) (stack_pre: Z) (xs: (@list Z)) (head: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (value_pre <= INT_MAX)) (PreH2 : (value_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_data = 0)) (PreH5 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> head)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> retval)
  **  (sll head xs )
|--
  (Stack stack_pre (cons (value_pre) (xs)) )
.

Definition stack_push_partial_solve_wit_1 := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
.

(*----- Function stack_pop -----*)

Definition stack_pop_entail_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) (value: Z) ,
  (Stack stack_pre (cons (value) (xs)) )
|--
  EX (next: Z)  (head: Z) ,
  “ (head <> 0) ”
  &&  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((head)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((head)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sll next xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) (value: Z) ,
  (Stack stack_pre (cons (value) (xs)) )
|--
  EX (next: Z)  (head: Z) ,
  “ (head <> 0) ”
  &&  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((head)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((head)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sll next xs )
).

Definition stack_pop_return_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) (value: Z) (head: Z) (next: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> next)
  **  (sll next xs )
|--
  “ (value = value) ”
  &&  (Stack stack_pre xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (next: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> next)
  **  (sll next xs )
|--
  (Stack stack_pre xs )
).

Definition stack_pop_return_wit_1_split_goal_spatial := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (next: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> next)
  **  (sll next xs )
|--
  (Stack stack_pre xs )
.

Definition stack_pop_partial_solve_wit_1 := 
forall (stack_pre: Z) (xs: (@list Z)) (value: Z) (head: Z) (next: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> next)
  **  ((&((head)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((head)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sll next xs )
|--
  “ (head <> 0) ”
  &&  ((&((head)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((head)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> next)
  **  (sll next xs )
.

(*----- Function stack_dispose -----*)

Definition stack_dispose_safety_wit_1 := 
forall (stack_pre: Z) (cur: Z) (rest: (@list Z)) (head: Z) ,
  ((( &( "stack" ) )) # Ptr  |-> stack_pre)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (sll cur rest )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stack_dispose_entail_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
).

Definition stack_dispose_entail_wit_2 := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  EX (rest: (@list Z)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head rest )
.

Definition stack_dispose_entail_wit_3 := 
forall (stack_pre: Z) (cur: Z) (rest_2: (@list Z)) (head: Z) (PreH1 : (cur <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll cur rest_2 )
|--
  EX (rest: (@list Z))  (next: Z)  (value: Z) ,
  “ (cur <> 0) ”
  &&  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((cur)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((cur)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sll next rest )
.

Definition stack_dispose_entail_wit_4 := 
forall (stack_pre: Z) (rest_2: (@list Z)) (next: Z) (cur: Z) (head: Z) (PreH1 : (cur <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll next rest_2 )
|--
  EX (rest: (@list Z)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll next rest )
.

Definition stack_dispose_return_wit_1 := 
(
forall (cur: Z) (rest: (@list Z)) (PreH1 : (cur = 0)) ,
  (sll cur rest )
|--
  TT && emp 
) \/
(
forall (cur: Z) (rest: (@list Z)) (PreH1 : (cur = 0)) ,
  (sll cur rest )
|--
  TT && emp 
).

Definition stack_dispose_return_wit_1_split_goal_spatial := 
forall (cur: Z) (rest: (@list Z)) (PreH1 : (cur = 0)) ,
  (sll cur rest )
|--
  TT && emp 
.

Definition stack_dispose_partial_solve_wit_1 := 
forall (stack_pre: Z) (rest: (@list Z)) (next: Z) (value: Z) (cur: Z) (head: Z) (PreH1 : (cur <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  ((&((cur)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((cur)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sll next rest )
|--
  “ (cur <> 0) ”
  &&  ((&((cur)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((cur)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll next rest )
.

Definition stack_dispose_partial_solve_wit_2 := 
forall (stack_pre: Z) (cur: Z) (rest: (@list Z)) (head: Z) (PreH1 : (cur = 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll cur rest )
|--
  “ (cur = 0) ”
  &&  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll cur rest )
.

(*----- Function stack_empty -----*)

Definition stack_empty_safety_wit_1 := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) ,
  ((( &( "stack" ) )) # Ptr  |-> stack_pre)
  **  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stack_empty_entail_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) ,
  (Stack stack_pre xs )
|--
  EX (head: Z) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
).

Definition stack_empty_return_wit_1 := 
(
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Stack stack_pre xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Stack stack_pre xs )
).

Definition stack_empty_return_wit_1_split_goal_1 := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 0 ) ”
.

Definition stack_empty_return_wit_1_split_goal_spatial := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head <> 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  (Stack stack_pre xs )
.

Definition stack_empty_return_wit_2 := 
(
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head = 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Stack stack_pre xs )
) \/
(
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head = 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Stack stack_pre xs )
).

Definition stack_empty_return_wit_2_split_goal_1 := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head = 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  “ (EmptyFlag xs 1 ) ”
.

Definition stack_empty_return_wit_2_split_goal_spatial := 
forall (stack_pre: Z) (xs: (@list Z)) (head: Z) (PreH1 : (head = 0)) ,
  ((&((stack_pre)  # "stack" ->ₛ "head")) # Ptr  |-> head)
  **  (sll head xs )
|--
  (Stack stack_pre xs )
.

(*----- Function stack_reverse_transfer -----*)

Definition stack_reverse_transfer_entail_wit_1 := 
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Stack source_pre xs )
  **  (Stack destination_pre ys )
|--
  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre xs )
  **  (Stack destination_pre (app ((rev ((@nil Z)))) (ys)) )
) \/
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Stack source_pre xs )
  **  (Stack destination_pre ys )
|--
  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre xs )
  **  (Stack destination_pre (app ((rev ((@nil Z)))) (ys)) )
).

Definition stack_reverse_transfer_entail_wit_1_split_goal_1 := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Stack source_pre xs )
  **  (Stack destination_pre ys )
|--
  “ (xs = (app ((@nil Z)) (xs))) ”
.

Definition stack_reverse_transfer_entail_wit_1_split_goal_spatial := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Stack source_pre xs )
  **  (Stack destination_pre ys )
|--
  (Stack source_pre xs )
  **  (Stack destination_pre (app ((rev ((@nil Z)))) (ys)) )
.

Definition stack_reverse_transfer_entail_wit_2 := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre xs )
  **  (Stack destination_pre (app ((rev ((@nil Z)))) (ys)) )
|--
  EX (done: (@list Z))  (todo: (@list Z)) ,
  “ (xs = (app (done) (todo))) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
.

Definition stack_reverse_transfer_entail_wit_3 := 
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (xs = (app (done_2) (todo)))) (PreH4 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done_2))) (ys)) )
|--
  EX (done: (@list Z))  (value: Z)  (rest: (@list Z)) ,
  “ (xs = (app (done) ((cons (value) (rest))))) ”
  &&  (Stack source_pre (cons (value) (rest)) )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
) \/
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (xs = (app (done_2) (todo)))) (PreH4 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done_2))) (ys)) )
|--
  EX (done: (@list Z))  (value: Z)  (rest: (@list Z)) ,
  “ (xs = (app (done) ((cons (value) (rest))))) ”
  &&  (Stack source_pre (cons (value) (rest)) )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
).

Definition stack_reverse_transfer_entail_wit_4 := 
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (value: Z) (rest: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (xs = (app (done_2) ((cons (value) (rest)))))) ,
  (Stack destination_pre (cons (retval) ((app ((rev (done_2))) (ys)))) )
  **  (Stack source_pre rest )
|--
  EX (done: (@list Z))  (todo: (@list Z)) ,
  “ (xs = (app (done) (todo))) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
) \/
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (value: Z) (rest: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (xs = (app (done_2) ((cons (value) (rest)))))) ,
  (Stack destination_pre (cons (retval) ((app ((rev (done_2))) (ys)))) )
  **  (Stack source_pre rest )
|--
  EX (done: (@list Z))  (todo: (@list Z)) ,
  “ (xs = (app (done) (todo))) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
).

Definition stack_reverse_transfer_return_wit_1 := 
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (xs = (app (done) (todo)))) (PreH4 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  (Stack source_pre (@nil Z) )
  **  (Stack destination_pre (app ((rev (xs))) (ys)) )
) \/
(
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (xs = (app (done) (todo)))) (PreH4 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  (Stack source_pre (@nil Z) )
  **  (Stack destination_pre (app ((rev (xs))) (ys)) )
).

Definition stack_reverse_transfer_return_wit_1_split_goal_spatial := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (xs = (app (done) (todo)))) (PreH4 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  (Stack source_pre (@nil Z) )
  **  (Stack destination_pre (app ((rev (xs))) (ys)) )
.

Definition stack_reverse_transfer_partial_solve_wit_1 := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (xs = (app (done) (todo)))) (PreH2 : (xs = (app ((@nil Z)) (xs)))) ,
  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  “ (xs = (app (done) (todo))) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Stack source_pre todo )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
.

Definition stack_reverse_transfer_partial_solve_wit_2 := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (PreH1 : (xs = (app (done) ((cons (value) (rest)))))) ,
  (Stack source_pre (cons (value) (rest)) )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  “ (xs = (app (done) ((cons (value) (rest))))) ”
  &&  (Stack source_pre (cons (value) (rest)) )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
.

Definition stack_reverse_transfer_partial_solve_wit_3 := 
forall (destination_pre: Z) (source_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (xs = (app (done) ((cons (value) (rest)))))) ,
  (Stack source_pre rest )
  **  (Stack destination_pre (app ((rev (done))) (ys)) )
|--
  “ (retval = value) ” 
  &&  “ (xs = (app (done) ((cons (value) (rest))))) ”
  &&  (Stack destination_pre (app ((rev (done))) (ys)) )
  **  (Stack source_pre rest )
.

(*----- Function stack_fill -----*)

Definition stack_fill_safety_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "back" ) )) # Ptr  |-> back_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Stack back_pre (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stack_fill_safety_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i_2: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= n_pre)) (PreH7 : (i_2 = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (cons ((Znth i xs 0)) ((rev ((sublist (0) (i) (xs)))))) )
  **  (IntArray.full values_pre n_pre xs )
  **  ((( &( "back" ) )) # Ptr  |-> back_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition stack_fill_entail_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack back_pre (rev ((sublist (0) (0) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (@nil Z) )
|--
  (Stack back_pre (rev ((sublist (0) (0) (xs)))) )
).

Definition stack_fill_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (@nil Z) )
|--
  (Stack back_pre (rev ((sublist (0) (0) (xs)))) )
.

Definition stack_fill_entail_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (rev ((sublist (0) (i) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack back_pre (rev ((sublist (0) (i) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
.

Definition stack_fill_entail_wit_3 := 
(
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (cons ((Znth i_2 xs 0)) ((rev ((sublist (0) (i_2) (xs)))))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack back_pre (rev ((sublist (0) ((i_2 + 1 )) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (cons ((Znth i_2 xs 0)) ((rev ((sublist (0) (i_2) (xs)))))) )
|--
  (Stack back_pre (rev ((sublist (0) ((i_2 + 1 )) (xs)))) )
).

Definition stack_fill_entail_wit_3_split_goal_spatial := 
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (cons ((Znth i_2 xs 0)) ((rev ((sublist (0) (i_2) (xs)))))) )
|--
  (Stack back_pre (rev ((sublist (0) ((i_2 + 1 )) (xs)))) )
.

Definition stack_fill_return_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  (Stack back_pre (rev (xs)) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
|--
  (Stack back_pre (rev (xs)) )
).

Definition stack_fill_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
|--
  (Stack back_pre (rev (xs)) )
.

Definition stack_fill_partial_solve_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (((values_pre + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 xs 0))
  **  (IntArray.missing_i values_pre i_2 0 n_pre xs )
  **  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
.

Definition stack_fill_partial_solve_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (back_pre: Z) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : (0 <= i_2)) (PreH6 : (i_2 <= n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (IntArray.full values_pre n_pre xs )
  **  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack back_pre (rev ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
.

(*----- Function queue_take -----*)

Definition queue_take_entail_wit_1 := 
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) ,
  (QueuePair front_pre back_pre (cons (value) (rest)) )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ ((cons (value) (rest)) = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre fronts )
  **  (Stack back_pre backs )
) \/
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) ,
  (QueuePair front_pre back_pre (cons (value) (rest)) )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ ((cons (value) (rest)) = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre fronts )
  **  (Stack back_pre backs )
).

Definition queue_take_entail_wit_2_1 := 
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts_2: (@list Z)) (backs_2: (@list Z)) (retval: Z) (PreH1 : (EmptyFlag fronts_2 retval )) (PreH2 : ((cons (value) (rest)) = (app (fronts_2) ((rev (backs_2)))))) (PreH3 : (retval <> 0)) ,
  (Stack back_pre (@nil Z) )
  **  (Stack front_pre (app ((rev (backs_2))) (fronts_2)) )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ (rest = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
) \/
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts_2: (@list Z)) (backs_2: (@list Z)) (retval: Z) (PreH1 : (EmptyFlag fronts_2 retval )) (PreH2 : ((cons (value) (rest)) = (app (fronts_2) ((rev (backs_2)))))) (PreH3 : (retval <> 0)) ,
  (Stack back_pre (@nil Z) )
  **  (Stack front_pre (app ((rev (backs_2))) (fronts_2)) )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ (rest = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
).

Definition queue_take_entail_wit_2_2 := 
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts_2: (@list Z)) (backs_2: (@list Z)) (retval: Z) (PreH1 : (EmptyFlag fronts_2 retval )) (PreH2 : ((cons (value) (rest)) = (app (fronts_2) ((rev (backs_2)))))) (PreH3 : (retval = 0)) ,
  (Stack front_pre fronts_2 )
  **  (Stack back_pre backs_2 )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ (rest = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
) \/
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts_2: (@list Z)) (backs_2: (@list Z)) (retval: Z) (PreH1 : (EmptyFlag fronts_2 retval )) (PreH2 : ((cons (value) (rest)) = (app (fronts_2) ((rev (backs_2)))))) (PreH3 : (retval = 0)) ,
  (Stack front_pre fronts_2 )
  **  (Stack back_pre backs_2 )
|--
  EX (fronts: (@list Z))  (backs: (@list Z)) ,
  “ (rest = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
).

Definition queue_take_return_wit_1 := 
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (rest = (app (fronts) ((rev (backs)))))) ,
  (Stack front_pre fronts )
  **  (Stack back_pre backs )
|--
  “ (retval = value) ”
  &&  (QueuePair front_pre back_pre rest )
) \/
(
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (rest = (app (fronts) ((rev (backs)))))) ,
  (Stack front_pre fronts )
  **  (Stack back_pre backs )
|--
  (QueuePair front_pre back_pre rest )
).

Definition queue_take_return_wit_1_split_goal_spatial := 
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (rest = (app (fronts) ((rev (backs)))))) ,
  (Stack front_pre fronts )
  **  (Stack back_pre backs )
|--
  (QueuePair front_pre back_pre rest )
.

Definition queue_take_partial_solve_wit_1 := 
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (PreH1 : ((cons (value) (rest)) = (app (fronts) ((rev (backs)))))) ,
  (Stack front_pre fronts )
  **  (Stack back_pre backs )
|--
  “ ((cons (value) (rest)) = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre fronts )
  **  (Stack back_pre backs )
.

Definition queue_take_partial_solve_wit_2 := 
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (retval: Z) (PreH1 : (EmptyFlag fronts retval )) (PreH2 : ((cons (value) (rest)) = (app (fronts) ((rev (backs)))))) (PreH3 : (retval <> 0)) ,
  (Stack front_pre fronts )
  **  (Stack back_pre backs )
|--
  “ (EmptyFlag fronts retval ) ” 
  &&  “ ((cons (value) (rest)) = (app (fronts) ((rev (backs))))) ” 
  &&  “ (retval <> 0) ”
  &&  (Stack back_pre backs )
  **  (Stack front_pre fronts )
.

Definition queue_take_partial_solve_wit_3 := 
forall (back_pre: Z) (front_pre: Z) (rest: (@list Z)) (value: Z) (fronts: (@list Z)) (backs: (@list Z)) (PreH1 : (rest = (app (fronts) ((rev (backs)))))) ,
  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
|--
  “ (rest = (app (fronts) ((rev (backs))))) ”
  &&  (Stack front_pre (cons (value) (fronts)) )
  **  (Stack back_pre backs )
.

(*----- Function queue_drain -----*)

Definition queue_drain_safety_wit_1 := 
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "front" ) )) # Ptr  |-> front_pre)
  **  ((( &( "back" ) )) # Ptr  |-> back_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (QueuePair front_pre back_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition queue_drain_safety_wit_2 := 
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) ,
  (IntArray.full out_pre n_pre (replace_Znth (i) (retval) ((app (done) ((sublist (i) (n_pre) (old)))))) )
  **  (QueuePair front_pre back_pre rest )
  **  ((( &( "front" ) )) # Ptr  |-> front_pre)
  **  ((( &( "back" ) )) # Ptr  |-> back_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition queue_drain_entail_wit_1 := 
(
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (QueuePair front_pre back_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (QueuePair front_pre back_pre xs )
  **  (IntArray.full out_pre n_pre (app ((@nil Z)) ((sublist (0) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  TT && emp 
|--
  “ (xs = (app ((@nil Z)) (xs))) ” 
  &&  “ (old = (app ((@nil Z)) ((sublist (0) (n_pre) (old))))) ”
  &&  emp
).

Definition queue_drain_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (xs = (app ((@nil Z)) (xs)))
.

Definition queue_drain_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (old = (app ((@nil Z)) ((sublist (0) (n_pre) (old)))))
.

Definition queue_drain_entail_wit_2 := 
(
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre xs )
  **  (IntArray.full out_pre n_pre (app ((@nil Z)) ((sublist (i) (n_pre) (old)))) )
|--
  EX (done: (@list Z))  (todo: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) (todo))) ” 
  &&  “ ((Zlength (done)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (QueuePair front_pre back_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app ((@nil Z)) (xs)))) ,
  TT && emp 
|--
  EX (done: (@list Z)) ,
  “ ((app ((@nil Z)) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old)))) = (app (done) ((sublist (0) ((Zlength ((app ((@nil Z)) (xs))))) (old))))) ” 
  &&  “ ((app ((@nil Z)) (xs)) = (app (done) ((app ((@nil Z)) (xs))))) ” 
  &&  “ ((Zlength (done)) = 0) ” 
  &&  “ (0 <= 0) ”
  &&  emp
).

Definition queue_drain_entail_wit_3 := 
(
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done_2: (@list Z)) (todo: (@list Z)) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done_2) (todo)))) (PreH7 : ((Zlength (done_2)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
  **  (IntArray.full out_pre n_pre (app (done_2) ((sublist (i) (n_pre) (old)))) )
|--
  EX (done: (@list Z))  (value: Z)  (rest: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) ((cons (value) (rest))))) ” 
  &&  “ ((Zlength (done)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
  &&  (QueuePair front_pre back_pre (cons (value) (rest)) )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done_2: (@list Z)) (todo: (@list Z)) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done_2) (todo)))) (PreH7 : ((Zlength (done_2)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
|--
  EX (done: (@list Z))  (value: Z)  (rest: (@list Z)) ,
  “ ((app (done_2) ((sublist (i) (n_pre) (old)))) = (app (done) ((sublist (i) (n_pre) (old))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) ((cons (value) (rest))))) ” 
  &&  “ ((Zlength (done)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
  &&  (QueuePair front_pre back_pre (cons (value) (rest)) )
).

Definition queue_drain_entail_wit_4 := 
(
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (value: Z) (rest: (@list Z)) (i_2: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done_2) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done_2)) = i_2)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n_pre)) ,
  (IntArray.full out_pre n_pre (replace_Znth (i_2) (retval) ((app (done_2) ((sublist (i_2) (n_pre) (old)))))) )
  **  (QueuePair front_pre back_pre rest )
|--
  EX (done: (@list Z))  (todo: (@list Z))  (i: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) (todo))) ” 
  &&  “ ((Zlength (done)) = (i_2 + 1 )) ” 
  &&  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (QueuePair front_pre back_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist ((i_2 + 1 )) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (value: Z) (rest: (@list Z)) (i_2: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done_2) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done_2)) = i_2)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n_pre)) ,
  TT && emp 
|--
  EX (done: (@list Z)) ,
  “ ((replace_Znth ((Zlength (done_2))) (value) ((app (done_2) ((sublist ((Zlength (done_2))) ((Zlength ((app (done_2) ((cons (value) (rest))))))) (old)))))) = (app (done) ((sublist (((Zlength (done_2)) + 1 )) ((Zlength ((app (done_2) ((cons (value) (rest))))))) (old))))) ” 
  &&  “ ((app (done_2) ((cons (value) (rest)))) = (app (done) (rest))) ” 
  &&  “ ((Zlength (done)) = ((Zlength (done_2)) + 1 )) ” 
  &&  “ (0 <= ((Zlength (done_2)) + 1 )) ” 
  &&  “ (((Zlength (done_2)) + 1 ) <= (Zlength ((app (done_2) ((cons (value) (rest))))))) ” 
  &&  “ ((app (done_2) ((cons (value) (rest)))) = (app ((@nil Z)) ((app (done_2) ((cons (value) (rest))))))) ”
  &&  emp
).

Definition queue_drain_return_wit_1 := 
(
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) (todo)))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
|--
  “ (i = n_pre) ”
  &&  (QueuePair front_pre back_pre (@nil Z) )
  **  (IntArray.full out_pre n_pre xs )
) \/
(
forall (n_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) (todo)))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
|--
  “ ((app (done) ((sublist (i) (n_pre) (old)))) = xs) ”
  &&  (QueuePair front_pre back_pre (@nil Z) )
).

Definition queue_drain_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) (todo)))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
|--
  “ ((app (done) ((sublist (i) (n_pre) (old)))) = xs) ”
.

Definition queue_drain_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) (todo)))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i <= n_pre)) (PreH10 : (i_2 = 0)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : ((Zlength (xs)) = n_pre)) (PreH14 : ((Zlength (old)) = n_pre)) (PreH15 : (xs = (app ((@nil Z)) (xs)))) ,
  (QueuePair front_pre back_pre todo )
|--
  (QueuePair front_pre back_pre (@nil Z) )
.

Definition queue_drain_partial_solve_wit_1 := 
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) (PreH5 : (xs = (app (done) ((cons (value) (rest)))))) (PreH6 : ((Zlength (done)) = i)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) ,
  (QueuePair front_pre back_pre (cons (value) (rest)) )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) ((cons (value) (rest))))) ” 
  &&  “ ((Zlength (done)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
  &&  (QueuePair front_pre back_pre (cons (value) (rest)) )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
.

Definition queue_drain_partial_solve_wit_2 := 
forall (n_pre: Z) (out_pre: Z) (back_pre: Z) (front_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) ,
  (QueuePair front_pre back_pre rest )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
|--
  “ (retval = value) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) ((cons (value) (rest))))) ” 
  &&  “ ((Zlength (done)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ”
  &&  (((out_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i out_pre i 0 n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
  **  (QueuePair front_pre back_pre rest )
.

(*----- Function two_stack_queue_client -----*)

Definition two_stack_queue_client_entail_wit_1 := 
(
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval_2 (rev (xs)) )
  **  (IntArray.full values_pre n_pre xs )
  **  (Stack retval (@nil Z) )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (QueuePair retval retval_2 xs )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval_2 (rev (xs)) )
  **  (Stack retval (@nil Z) )
|--
  (QueuePair retval retval_2 xs )
).

Definition two_stack_queue_client_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval_2 (rev (xs)) )
  **  (Stack retval (@nil Z) )
|--
  (QueuePair retval retval_2 xs )
.

Definition two_stack_queue_client_entail_wit_2 := 
(
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (back: Z) (front: Z) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) ,
  (QueuePair front back (@nil Z) )
  **  (IntArray.full out_pre n_pre xs )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (retval = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack front (@nil Z) )
  **  (Stack back (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (back: Z) (front: Z) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) ,
  (QueuePair front back (@nil Z) )
|--
  (Stack front (@nil Z) )
  **  (Stack back (@nil Z) )
).

Definition two_stack_queue_client_entail_wit_2_split_goal_spatial := 
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (back: Z) (front: Z) (retval: Z) (PreH1 : (retval = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) ,
  (QueuePair front back (@nil Z) )
|--
  (Stack front (@nil Z) )
  **  (Stack back (@nil Z) )
.

Definition two_stack_queue_client_return_wit_1 := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (xs: (@list Z)) (count: Z) (PreH1 : (count = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) ,
  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
|--
  “ (count = n_pre) ”
  &&  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
.

Definition two_stack_queue_client_partial_solve_wit_1 := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
.

Definition two_stack_queue_client_partial_solve_wit_2 := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (Stack retval (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
.

Definition two_stack_queue_client_partial_solve_wit_3_pure := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval_2 (@nil Z) )
  **  ((( &( "back" ) )) # Ptr  |-> retval_2)
  **  (Stack retval (@nil Z) )
  **  ((( &( "front" ) )) # Ptr  |-> retval)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
.

Definition two_stack_queue_client_partial_solve_wit_3_aux := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Stack retval_2 (@nil Z) )
  **  (Stack retval (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (Stack retval_2 (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (Stack retval (@nil Z) )
  **  (IntArray.full out_pre n_pre old )
.

Definition two_stack_queue_client_partial_solve_wit_3 := two_stack_queue_client_partial_solve_wit_3_pure -> two_stack_queue_client_partial_solve_wit_3_aux.

Definition two_stack_queue_client_partial_solve_wit_4_pure := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (back: Z) (front: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "back" ) )) # Ptr  |-> back)
  **  ((( &( "front" ) )) # Ptr  |-> front)
  **  (QueuePair front back xs )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
.

Definition two_stack_queue_client_partial_solve_wit_4_aux := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (old: (@list Z)) (xs: (@list Z)) (back: Z) (front: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (QueuePair front back xs )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ”
  &&  (QueuePair front back xs )
  **  (IntArray.full out_pre n_pre old )
  **  (IntArray.full values_pre n_pre xs )
.

Definition two_stack_queue_client_partial_solve_wit_4 := two_stack_queue_client_partial_solve_wit_4_pure -> two_stack_queue_client_partial_solve_wit_4_aux.

Definition two_stack_queue_client_partial_solve_wit_5 := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (xs: (@list Z)) (count: Z) (front: Z) (back: Z) (PreH1 : (count = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) ,
  (Stack front (@nil Z) )
  **  (Stack back (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
|--
  “ (count = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack front (@nil Z) )
  **  (Stack back (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
.

Definition two_stack_queue_client_partial_solve_wit_6 := 
forall (out_pre: Z) (n_pre: Z) (values_pre: Z) (xs: (@list Z)) (count: Z) (back: Z) (PreH1 : (count = n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) ,
  (Stack back (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
|--
  “ (count = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Stack back (@nil Z) )
  **  (IntArray.full values_pre n_pre xs )
  **  (IntArray.full out_pre n_pre xs )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_stack_create_safety_wit_1 : stack_create_safety_wit_1.
Axiom proof_of_stack_create_return_wit_1 : stack_create_return_wit_1.
Axiom proof_of_stack_create_partial_solve_wit_1 : stack_create_partial_solve_wit_1.
Axiom proof_of_stack_push_entail_wit_1 : stack_push_entail_wit_1.
Axiom proof_of_stack_push_return_wit_1 : stack_push_return_wit_1.
Axiom proof_of_stack_push_partial_solve_wit_1 : stack_push_partial_solve_wit_1.
Axiom proof_of_stack_pop_entail_wit_1 : stack_pop_entail_wit_1.
Axiom proof_of_stack_pop_return_wit_1 : stack_pop_return_wit_1.
Axiom proof_of_stack_pop_partial_solve_wit_1 : stack_pop_partial_solve_wit_1.
Axiom proof_of_stack_dispose_safety_wit_1 : stack_dispose_safety_wit_1.
Axiom proof_of_stack_dispose_entail_wit_1 : stack_dispose_entail_wit_1.
Axiom proof_of_stack_dispose_entail_wit_2 : stack_dispose_entail_wit_2.
Axiom proof_of_stack_dispose_entail_wit_3 : stack_dispose_entail_wit_3.
Axiom proof_of_stack_dispose_entail_wit_4 : stack_dispose_entail_wit_4.
Axiom proof_of_stack_dispose_return_wit_1 : stack_dispose_return_wit_1.
Axiom proof_of_stack_dispose_partial_solve_wit_1 : stack_dispose_partial_solve_wit_1.
Axiom proof_of_stack_dispose_partial_solve_wit_2 : stack_dispose_partial_solve_wit_2.
Axiom proof_of_stack_empty_safety_wit_1 : stack_empty_safety_wit_1.
Axiom proof_of_stack_empty_entail_wit_1 : stack_empty_entail_wit_1.
Axiom proof_of_stack_empty_return_wit_1 : stack_empty_return_wit_1.
Axiom proof_of_stack_empty_return_wit_2 : stack_empty_return_wit_2.
Axiom proof_of_stack_reverse_transfer_entail_wit_1 : stack_reverse_transfer_entail_wit_1.
Axiom proof_of_stack_reverse_transfer_entail_wit_2 : stack_reverse_transfer_entail_wit_2.
Axiom proof_of_stack_reverse_transfer_entail_wit_3 : stack_reverse_transfer_entail_wit_3.
Axiom proof_of_stack_reverse_transfer_entail_wit_4 : stack_reverse_transfer_entail_wit_4.
Axiom proof_of_stack_reverse_transfer_return_wit_1 : stack_reverse_transfer_return_wit_1.
Axiom proof_of_stack_reverse_transfer_partial_solve_wit_1 : stack_reverse_transfer_partial_solve_wit_1.
Axiom proof_of_stack_reverse_transfer_partial_solve_wit_2 : stack_reverse_transfer_partial_solve_wit_2.
Axiom proof_of_stack_reverse_transfer_partial_solve_wit_3 : stack_reverse_transfer_partial_solve_wit_3.
Axiom proof_of_stack_fill_safety_wit_1 : stack_fill_safety_wit_1.
Axiom proof_of_stack_fill_safety_wit_2 : stack_fill_safety_wit_2.
Axiom proof_of_stack_fill_entail_wit_1 : stack_fill_entail_wit_1.
Axiom proof_of_stack_fill_entail_wit_2 : stack_fill_entail_wit_2.
Axiom proof_of_stack_fill_entail_wit_3 : stack_fill_entail_wit_3.
Axiom proof_of_stack_fill_return_wit_1 : stack_fill_return_wit_1.
Axiom proof_of_stack_fill_partial_solve_wit_1 : stack_fill_partial_solve_wit_1.
Axiom proof_of_stack_fill_partial_solve_wit_2 : stack_fill_partial_solve_wit_2.
Axiom proof_of_queue_take_entail_wit_1 : queue_take_entail_wit_1.
Axiom proof_of_queue_take_entail_wit_2_1 : queue_take_entail_wit_2_1.
Axiom proof_of_queue_take_entail_wit_2_2 : queue_take_entail_wit_2_2.
Axiom proof_of_queue_take_return_wit_1 : queue_take_return_wit_1.
Axiom proof_of_queue_take_partial_solve_wit_1 : queue_take_partial_solve_wit_1.
Axiom proof_of_queue_take_partial_solve_wit_2 : queue_take_partial_solve_wit_2.
Axiom proof_of_queue_take_partial_solve_wit_3 : queue_take_partial_solve_wit_3.
Axiom proof_of_queue_drain_safety_wit_1 : queue_drain_safety_wit_1.
Axiom proof_of_queue_drain_safety_wit_2 : queue_drain_safety_wit_2.
Axiom proof_of_queue_drain_entail_wit_1 : queue_drain_entail_wit_1.
Axiom proof_of_queue_drain_entail_wit_2 : queue_drain_entail_wit_2.
Axiom proof_of_queue_drain_entail_wit_3 : queue_drain_entail_wit_3.
Axiom proof_of_queue_drain_entail_wit_4 : queue_drain_entail_wit_4.
Axiom proof_of_queue_drain_return_wit_1 : queue_drain_return_wit_1.
Axiom proof_of_queue_drain_partial_solve_wit_1 : queue_drain_partial_solve_wit_1.
Axiom proof_of_queue_drain_partial_solve_wit_2 : queue_drain_partial_solve_wit_2.
Axiom proof_of_two_stack_queue_client_entail_wit_1 : two_stack_queue_client_entail_wit_1.
Axiom proof_of_two_stack_queue_client_entail_wit_2 : two_stack_queue_client_entail_wit_2.
Axiom proof_of_two_stack_queue_client_return_wit_1 : two_stack_queue_client_return_wit_1.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_1 : two_stack_queue_client_partial_solve_wit_1.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_2 : two_stack_queue_client_partial_solve_wit_2.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_3_pure : two_stack_queue_client_partial_solve_wit_3_pure.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_3 : two_stack_queue_client_partial_solve_wit_3.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_4_pure : two_stack_queue_client_partial_solve_wit_4_pure.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_4 : two_stack_queue_client_partial_solve_wit_4.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_5 : two_stack_queue_client_partial_solve_wit_5.
Axiom proof_of_two_stack_queue_client_partial_solve_wit_6 : two_stack_queue_client_partial_solve_wit_6.

End VC_Correct.
