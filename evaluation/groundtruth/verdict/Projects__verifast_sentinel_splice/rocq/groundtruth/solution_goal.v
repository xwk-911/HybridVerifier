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
Require Import PVbench.Projects.verifast_sentinel_splice.rocq.spec_lib.
Require Import PVbench.Projects.verifast_sentinel_splice.rocq.helper_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

(*----- Function queue_create -----*)

Definition queue_create_return_wit_1 := 
(
forall (retval_last: Z) (retval_first: Z) (retval: Z) (retval_next: Z) (retval_data: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_data = 0)) (PreH3 : (retval_next = 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval_first = 0)) (PreH6 : (retval_last = 0)) ,
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "queue" ->ₛ "first")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "last")) # Ptr  |-> retval_2)
|--
  (Queue retval (@nil Z) )
) \/
(
forall (retval_last: Z) (retval_first: Z) (retval: Z) (retval_next: Z) (retval_data: Z) (retval_2: Z) (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_data = 0)) (PreH5 : (retval_next = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_first = 0)) (PreH8 : (retval_last = 0)) ,
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "queue" ->ₛ "first")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "last")) # Ptr  |-> retval_2)
|--
  (Queue retval (@nil Z) )
).

Definition queue_create_return_wit_1_split_goal_spatial := 
forall (retval_last: Z) (retval_first: Z) (retval: Z) (retval_next: Z) (retval_data: Z) (retval_2: Z) (PreH1 : (retval_data <= INT_MAX)) (PreH2 : (retval_data >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval_data = 0)) (PreH5 : (retval_next = 0)) (PreH6 : (retval <> 0)) (PreH7 : (retval_first = 0)) (PreH8 : (retval_last = 0)) ,
  ((&((retval_2)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval_2)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((retval)  # "queue" ->ₛ "first")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "queue" ->ₛ "last")) # Ptr  |-> retval_2)
|--
  (Queue retval (@nil Z) )
.

Definition queue_create_partial_solve_wit_1 := 
  TT && emp 
|--
  TT && emp 
.

Definition queue_create_partial_solve_wit_2 := 
forall (retval_last: Z) (retval_first: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_first = 0)) (PreH3 : (retval_last = 0)) ,
  ((&((retval)  # "queue" ->ₛ "first")) # Ptr  |-> retval_first)
  **  ((&((retval)  # "queue" ->ₛ "last")) # Ptr  |-> retval_last)
|--
  “ (retval <> 0) ” 
  &&  “ (retval_first = 0) ” 
  &&  “ (retval_last = 0) ”
  &&  ((&((retval)  # "queue" ->ₛ "first")) # Ptr  |-> retval_first)
  **  ((&((retval)  # "queue" ->ₛ "last")) # Ptr  |-> retval_last)
.

(*----- Function queue_put -----*)

Definition queue_put_entail_wit_1 := 
(
forall (q_pre: Z) (xs: (@list Z)) ,
  (Queue q_pre xs )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (last: Z)  (first: Z) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
) \/
(
forall (q_pre: Z) (xs: (@list Z)) ,
  (Queue q_pre xs )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (last: Z)  (first: Z) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
).

Definition queue_put_return_wit_1 := 
(
forall (value_pre: Z) (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_data = 0)) (PreH3 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> retval)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> retval)
|--
  (Queue q_pre (app (xs) ((cons (value_pre) ((@nil Z))))) )
) \/
(
forall (value_pre: Z) (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (value_pre <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (value_pre >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_data = 0)) (PreH7 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> retval)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> retval)
|--
  (Queue q_pre (app (xs) ((cons (value_pre) ((@nil Z))))) )
).

Definition queue_put_return_wit_1_split_goal_spatial := 
forall (value_pre: Z) (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (retval_next: Z) (retval_data: Z) (retval: Z) (PreH1 : (value_pre <= INT_MAX)) (PreH2 : (retval_data <= INT_MAX)) (PreH3 : (value_pre >= INT_MIN)) (PreH4 : (retval_data >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval_data = 0)) (PreH7 : (retval_next = 0)) ,
  ((&((retval)  # "list" ->ₛ "data")) # Int  |-> retval_data)
  **  ((&((retval)  # "list" ->ₛ "next")) # Ptr  |-> retval_next)
  **  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> retval)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> value_pre)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> retval)
|--
  (Queue q_pre (app (xs) ((cons (value_pre) ((@nil Z))))) )
.

Definition queue_put_partial_solve_wit_1 := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
.

(*----- Function queue_get -----*)

Definition queue_get_entail_wit_1 := 
(
forall (q_pre: Z) (xs: (@list Z)) (value: Z) ,
  (Queue q_pre (cons (value) (xs)) )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (next: Z)  (last: Z)  (first: Z) ,
  “ (first <> 0) ” 
  &&  “ (first <> last) ”
  &&  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
) \/
(
forall (q_pre: Z) (xs: (@list Z)) (value: Z) ,
  (Queue q_pre (cons (value) (xs)) )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (next: Z)  (last: Z)  (first: Z) ,
  “ (first <> 0) ” 
  &&  “ (first <> last) ”
  &&  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
).

Definition queue_get_return_wit_1 := 
(
forall (q_pre: Z) (xs: (@list Z)) (value: Z) (first: Z) (last: Z) (next: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (first <> 0)) (PreH2 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (value = value) ”
  &&  (Queue q_pre xs )
) \/
(
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (next: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first <> 0)) (PreH4 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  (Queue q_pre xs )
).

Definition queue_get_return_wit_1_split_goal_spatial := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (next: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first <> 0)) (PreH4 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  (Queue q_pre xs )
.

Definition queue_get_partial_solve_wit_1 := 
forall (q_pre: Z) (xs: (@list Z)) (value: Z) (first: Z) (last: Z) (next: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (first <> 0)) (PreH2 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (first <> 0) ” 
  &&  “ (first <> last) ”
  &&  ((&((first)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> next)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg next last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
.

(*----- Function queue_empty -----*)

Definition queue_empty_entail_wit_1 := 
(
forall (q_pre: Z) (xs: (@list Z)) ,
  (Queue q_pre xs )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (last: Z)  (first: Z) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
) \/
(
forall (q_pre: Z) (xs: (@list Z)) ,
  (Queue q_pre xs )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (last: Z)  (first: Z) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
).

Definition queue_empty_return_wit_1 := 
(
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Queue q_pre xs )
) \/
(
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 0 ) ”
  &&  (Queue q_pre xs )
).

Definition queue_empty_return_wit_1_split_goal_1 := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 0 ) ”
.

Definition queue_empty_return_wit_1_split_goal_spatial := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first <> last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  (Queue q_pre xs )
.

Definition queue_empty_return_wit_2 := 
(
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (first = last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Queue q_pre xs )
) \/
(
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first = last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 1 ) ”
  &&  (Queue q_pre xs )
).

Definition queue_empty_return_wit_2_split_goal_1 := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first = last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (EmptyFlag xs 1 ) ”
.

Definition queue_empty_return_wit_2_split_goal_spatial := 
forall (q_pre: Z) (xs: (@list Z)) (first: Z) (last: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (sentinel_value <= INT_MAX)) (PreH2 : (sentinel_value >= INT_MIN)) (PreH3 : (first = last)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> last)
  **  (sllseg first last xs )
  **  ((&((last)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((last)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  (Queue q_pre xs )
.

(*----- Function queue_dispose -----*)

Definition queue_dispose_entail_wit_1 := 
(
forall (q_pre: Z) ,
  (Queue q_pre (@nil Z) )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (first: Z) ,
  “ (first <> 0) ”
  &&  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
) \/
(
forall (q_pre: Z) ,
  (Queue q_pre (@nil Z) )
|--
  EX (sentinel_next: Z)  (sentinel_value: Z)  (first: Z) ,
  “ (first <> 0) ”
  &&  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
).

Definition queue_dispose_return_wit_1 := 
forall (first: Z) (PreH1 : (first <> 0)) ,
  TT && emp 
|--
  TT && emp 
.

Definition queue_dispose_partial_solve_wit_1 := 
forall (q_pre: Z) (first: Z) (sentinel_value: Z) (sentinel_next: Z) (PreH1 : (first <> 0)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
  **  ((&((first)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
|--
  “ (first <> 0) ”
  &&  ((&((first)  # "list" ->ₛ "data")) # Int  |-> sentinel_value)
  **  ((&((first)  # "list" ->ₛ "next")) # Ptr  |-> sentinel_next)
  **  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
.

Definition queue_dispose_partial_solve_wit_2 := 
forall (q_pre: Z) (first: Z) (PreH1 : (first <> 0)) ,
  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
|--
  “ (first <> 0) ”
  &&  ((&((q_pre)  # "queue" ->ₛ "first")) # Ptr  |-> first)
  **  ((&((q_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first)
.

(*----- Function queue_fill -----*)

Definition queue_fill_safety_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Queue q_pre initial )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition queue_fill_safety_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i_2 = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app ((app (initial) ((sublist (0) (i) (xs))))) ((cons ((Znth i xs 0)) ((@nil Z))))) )
  **  (IntArray.full values_pre n_pre xs )
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "values" ) )) # Ptr  |-> values_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition queue_fill_entail_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre initial )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Queue q_pre (app (initial) ((sublist (0) (0) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre initial )
|--
  (Queue q_pre (app (initial) ((sublist (0) (0) (xs)))) )
).

Definition queue_fill_entail_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre initial )
|--
  (Queue q_pre (app (initial) ((sublist (0) (0) (xs)))) )
.

Definition queue_fill_entail_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (i = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app (initial) ((sublist (0) (i) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Queue q_pre (app (initial) ((sublist (0) (i) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
.

Definition queue_fill_entail_wit_3 := 
(
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app ((app (initial) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Queue q_pre (app (initial) ((sublist (0) ((i_2 + 1 )) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app ((app (initial) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) )
|--
  (Queue q_pre (app (initial) ((sublist (0) ((i_2 + 1 )) (xs)))) )
).

Definition queue_fill_entail_wit_3_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app ((app (initial) ((sublist (0) (i_2) (xs))))) ((cons ((Znth i_2 xs 0)) ((@nil Z))))) )
|--
  (Queue q_pre (app (initial) ((sublist (0) ((i_2 + 1 )) (xs)))) )
.

Definition queue_fill_return_wit_1 := 
(
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  (Queue q_pre (app (initial) (xs)) )
  **  (IntArray.full values_pre n_pre xs )
) \/
(
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
|--
  (Queue q_pre (app (initial) (xs)) )
).

Definition queue_fill_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 >= n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
|--
  (Queue q_pre (app (initial) (xs)) )
.

Definition queue_fill_partial_solve_wit_1 := 
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (((values_pre + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 xs 0))
  **  (IntArray.missing_i values_pre i_2 0 n_pre xs )
  **  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
.

Definition queue_fill_partial_solve_wit_2 := 
forall (n_pre: Z) (values_pre: Z) (q_pre: Z) (initial: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (PreH1 : (i_2 < n_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= n_pre)) (PreH6 : ((Zlength (xs)) = n_pre)) (PreH7 : (i = 0)) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 10000)) (PreH10 : ((Zlength (xs)) = n_pre)) ,
  (IntArray.full values_pre n_pre xs )
  **  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
|--
  “ (i_2 < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
  &&  (Queue q_pre (app (initial) ((sublist (0) (i_2) (xs)))) )
  **  (IntArray.full values_pre n_pre xs )
.

(*----- Function queue_drain -----*)

Definition queue_drain_safety_wit_1 := 
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (Queue q_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition queue_drain_safety_wit_2 := 
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) ,
  (IntArray.full out_pre n_pre (replace_Znth (i) (retval) ((app (done) ((sublist (i) (n_pre) (old)))))) )
  **  (Queue q_pre rest )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition queue_drain_entail_wit_1 := 
(
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) ,
  (Queue q_pre xs )
  **  (IntArray.full out_pre n_pre old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Queue q_pre xs )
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
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (i = 0)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre xs )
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
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (i = 0) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Queue q_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : (i = 0)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app ((@nil Z)) (xs)))) ,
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
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done_2: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done_2) (todo)))) (PreH8 : ((Zlength (done_2)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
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
  &&  (Queue q_pre (cons (value) (rest)) )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
) \/
(
forall (n_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done_2: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done_2) (todo)))) (PreH8 : ((Zlength (done_2)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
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
  &&  (Queue q_pre (cons (value) (rest)) )
).

Definition queue_drain_entail_wit_4 := 
(
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done_2: (@list Z)) (value: Z) (rest: (@list Z)) (i_2: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done_2) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done_2)) = i_2)) (PreH8 : (0 <= i_2)) (PreH9 : (i_2 < n_pre)) ,
  (IntArray.full out_pre n_pre (replace_Znth (i_2) (retval) ((app (done_2) ((sublist (i_2) (n_pre) (old)))))) )
  **  (Queue q_pre rest )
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
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (i = 0) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Queue q_pre todo )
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
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done) (todo)))) (PreH8 : ((Zlength (done)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
|--
  “ (i = n_pre) ”
  &&  (Queue q_pre (@nil Z) )
  **  (IntArray.full out_pre n_pre xs )
) \/
(
forall (n_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done) (todo)))) (PreH8 : ((Zlength (done)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
|--
  “ (i = n_pre) ” 
  &&  “ ((app (done) ((sublist (i) (n_pre) (old)))) = xs) ”
  &&  (Queue q_pre (@nil Z) )
).

Definition queue_drain_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done) (todo)))) (PreH8 : ((Zlength (done)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
|--
  “ (i = n_pre) ”
.

Definition queue_drain_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done) (todo)))) (PreH8 : ((Zlength (done)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
|--
  “ ((app (done) ((sublist (i) (n_pre) (old)))) = xs) ”
.

Definition queue_drain_return_wit_1_split_goal_spatial := 
forall (n_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i_2: Z) (i: Z) (done: (@list Z)) (todo: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (EmptyFlag todo retval )) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (old)) = n_pre)) (PreH7 : (xs = (app (done) (todo)))) (PreH8 : ((Zlength (done)) = i)) (PreH9 : (0 <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 10000)) (PreH13 : (i_2 = 0)) (PreH14 : ((Zlength (xs)) = n_pre)) (PreH15 : ((Zlength (old)) = n_pre)) (PreH16 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
|--
  (Queue q_pre (@nil Z) )
.

Definition queue_drain_partial_solve_wit_1 := 
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (i: Z) (i_2: Z) (done: (@list Z)) (todo: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) (PreH5 : (xs = (app (done) (todo)))) (PreH6 : ((Zlength (done)) = i_2)) (PreH7 : (0 <= i_2)) (PreH8 : (i_2 <= n_pre)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 10000)) (PreH11 : (i = 0)) (PreH12 : ((Zlength (xs)) = n_pre)) (PreH13 : ((Zlength (old)) = n_pre)) (PreH14 : (xs = (app ((@nil Z)) (xs)))) ,
  (Queue q_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i_2) (n_pre) (old)))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app (done) (todo))) ” 
  &&  “ ((Zlength (done)) = i_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ (i = 0) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (old)) = n_pre) ” 
  &&  “ (xs = (app ((@nil Z)) (xs))) ”
  &&  (Queue q_pre todo )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i_2) (n_pre) (old)))) )
.

Definition queue_drain_partial_solve_wit_2 := 
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10000)) (PreH3 : ((Zlength (xs)) = n_pre)) (PreH4 : ((Zlength (old)) = n_pre)) (PreH5 : (xs = (app (done) ((cons (value) (rest)))))) (PreH6 : ((Zlength (done)) = i)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) ,
  (Queue q_pre (cons (value) (rest)) )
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
  &&  (Queue q_pre (cons (value) (rest)) )
  **  (IntArray.full out_pre n_pre (app (done) ((sublist (i) (n_pre) (old)))) )
.

Definition queue_drain_partial_solve_wit_3 := 
forall (n_pre: Z) (out_pre: Z) (q_pre: Z) (old: (@list Z)) (xs: (@list Z)) (done: (@list Z)) (value: Z) (rest: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = value)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (old)) = n_pre)) (PreH6 : (xs = (app (done) ((cons (value) (rest)))))) (PreH7 : ((Zlength (done)) = i)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) ,
  (Queue q_pre rest )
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
  **  (Queue q_pre rest )
.

(*----- Function queue_splice -----*)

Definition queue_splice_entail_wit_1 := 
(
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Queue first_pre xs )
  **  (Queue second_pre ys )
|--
  EX (sn2: Z)  (sv2: Z)  (sn1: Z)  (sv1: Z)  (l2: Z)  (f2: Z)  (l1: Z)  (f1: Z) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
) \/
(
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) ,
  (Queue first_pre xs )
  **  (Queue second_pre ys )
|--
  EX (sn2: Z)  (sv2: Z)  (sn1: Z)  (sv1: Z)  (l2: Z)  (f2: Z)  (l1: Z)  (f1: Z) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
).

Definition queue_splice_entail_wit_2 := 
(
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1_2: Z) (l1: Z) (f2: Z) (l2: Z) (sv1_2: Z) (sn1_2: Z) (sv2_2: Z) (sn2_2: Z) (PreH1 : (f2 <> l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1_2)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1_2 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1_2)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1_2)
  **  (sllseg f2 l2 ys )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2_2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2_2)
|--
  EX (sn2: Z)  (sv2: Z)  (next: Z)  (sn1: Z)  (sv1: Z)  (second_last: Z)  (second_first: Z)  (first_last: Z)  (f1: Z)  (value: Z)  (rest: (@list Z)) ,
  “ (ys = (cons (value) (rest))) ” 
  &&  “ (f2 <> l2) ” 
  &&  “ (f2 <> 0) ” 
  &&  “ (first_last = l1) ” 
  &&  “ (second_first = f2) ” 
  &&  “ (second_last = l2) ”
  &&  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> first_last)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> second_first)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> second_last)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  ((&((f2)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((f2)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
) \/
(
forall (ys: (@list Z)) (xs: (@list Z)) (f1_2: Z) (l1: Z) (f2: Z) (l2: Z) (PreH1 : (f2 <> l2)) ,
  (sllseg f1_2 l1 xs )
  **  (sllseg f2 l2 ys )
|--
  EX (next: Z)  (value: Z)  (rest: (@list Z)) ,
  “ (ys = (cons (value) (rest))) ” 
  &&  “ (f2 <> l2) ” 
  &&  “ (f2 <> 0) ”
  &&  (sllseg f1_2 l1 xs )
  **  ((&((f2)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((f2)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
).

Definition queue_splice_return_wit_1 := 
(
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (l1: Z) (f2: Z) (l2: Z) (sv1: Z) (sn1: Z) (PreH1 : (f2 = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
|--
  (Queue first_pre (app (xs) (ys)) )
) \/
(
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (l1: Z) (f2: Z) (l2: Z) (sv1: Z) (sn1: Z) (PreH1 : (sv1 <= INT_MAX)) (PreH2 : (sv1 >= INT_MIN)) (PreH3 : (f2 = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
|--
  (Queue first_pre (app (xs) (ys)) )
).

Definition queue_splice_return_wit_1_split_goal_spatial := 
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (l1: Z) (f2: Z) (l2: Z) (sv1: Z) (sn1: Z) (PreH1 : (sv1 <= INT_MAX)) (PreH2 : (sv1 >= INT_MIN)) (PreH3 : (f2 = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
|--
  (Queue first_pre (app (xs) (ys)) )
.

Definition queue_splice_return_wit_2 := 
(
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (sv2: Z) (sn2: Z) (value: Z) (next: Z) (rest: (@list Z)) (f2: Z) (l2: Z) (first_last: Z) (l1: Z) (second_first: Z) (second_last: Z) (PreH1 : (ys = (cons (value) (rest)))) (PreH2 : (f2 <> l2)) (PreH3 : (f2 <> 0)) (PreH4 : (first_last = l1)) (PreH5 : (second_first = f2)) (PreH6 : (second_last = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  (Queue first_pre (app (xs) (ys)) )
) \/
(
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (sv2: Z) (sn2: Z) (value: Z) (next: Z) (rest: (@list Z)) (f2: Z) (l2: Z) (first_last: Z) (l1: Z) (second_first: Z) (second_last: Z) (PreH1 : (sv2 <= INT_MAX)) (PreH2 : (value <= INT_MAX)) (PreH3 : (sv2 >= INT_MIN)) (PreH4 : (value >= INT_MIN)) (PreH5 : (ys = (cons (value) (rest)))) (PreH6 : (f2 <> l2)) (PreH7 : (f2 <> 0)) (PreH8 : (first_last = l1)) (PreH9 : (second_first = f2)) (PreH10 : (second_last = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  (Queue first_pre (app (xs) (ys)) )
).

Definition queue_splice_return_wit_2_split_goal_spatial := 
forall (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (sv2: Z) (sn2: Z) (value: Z) (next: Z) (rest: (@list Z)) (f2: Z) (l2: Z) (first_last: Z) (l1: Z) (second_first: Z) (second_last: Z) (PreH1 : (sv2 <= INT_MAX)) (PreH2 : (value <= INT_MAX)) (PreH3 : (sv2 >= INT_MIN)) (PreH4 : (value >= INT_MIN)) (PreH5 : (ys = (cons (value) (rest)))) (PreH6 : (f2 <> l2)) (PreH7 : (f2 <> 0)) (PreH8 : (first_last = l1)) (PreH9 : (second_first = f2)) (PreH10 : (second_last = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  (Queue first_pre (app (xs) (ys)) )
.

Definition queue_splice_partial_solve_wit_1 := 
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (l1: Z) (f2: Z) (l2: Z) (sv1: Z) (sn1: Z) (sv2: Z) (sn2: Z) (PreH1 : (f2 = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  “ (f2 = l2) ”
  &&  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
  **  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
.

Definition queue_splice_partial_solve_wit_2 := 
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (l1: Z) (f2: Z) (l2: Z) (sv1: Z) (sn1: Z) (PreH1 : (f2 = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
|--
  “ (f2 = l2) ”
  &&  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f2)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l1)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> sv1)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> sn1)
  **  (sllseg f2 l2 ys )
.

Definition queue_splice_partial_solve_wit_3 := 
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (sv2: Z) (sn2: Z) (value: Z) (next: Z) (rest: (@list Z)) (f2: Z) (l2: Z) (first_last: Z) (l1: Z) (second_first: Z) (second_last: Z) (PreH1 : (ys = (cons (value) (rest)))) (PreH2 : (f2 <> l2)) (PreH3 : (f2 <> 0)) (PreH4 : (first_last = l1)) (PreH5 : (second_first = f2)) (PreH6 : (second_last = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> second_first)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> second_last)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  ((&((f2)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((f2)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  “ (ys = (cons (value) (rest))) ” 
  &&  “ (f2 <> l2) ” 
  &&  “ (f2 <> 0) ” 
  &&  “ (first_last = l1) ” 
  &&  “ (second_first = f2) ” 
  &&  “ (second_last = l2) ”
  &&  ((&((f2)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((f2)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> second_first)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> second_last)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
.

Definition queue_splice_partial_solve_wit_4 := 
forall (second_pre: Z) (first_pre: Z) (ys: (@list Z)) (xs: (@list Z)) (f1: Z) (sv2: Z) (sn2: Z) (value: Z) (next: Z) (rest: (@list Z)) (f2: Z) (l2: Z) (first_last: Z) (l1: Z) (second_first: Z) (second_last: Z) (PreH1 : (ys = (cons (value) (rest)))) (PreH2 : (f2 <> l2)) (PreH3 : (f2 <> 0)) (PreH4 : (first_last = l1)) (PreH5 : (second_first = f2)) (PreH6 : (second_last = l2)) ,
  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> second_first)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> second_last)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
|--
  “ (ys = (cons (value) (rest))) ” 
  &&  “ (f2 <> l2) ” 
  &&  “ (f2 <> 0) ” 
  &&  “ (first_last = l1) ” 
  &&  “ (second_first = f2) ” 
  &&  “ (second_last = l2) ”
  &&  ((&((second_pre)  # "queue" ->ₛ "first")) # Ptr  |-> second_first)
  **  ((&((second_pre)  # "queue" ->ₛ "last")) # Ptr  |-> second_last)
  **  ((&((first_pre)  # "queue" ->ₛ "first")) # Ptr  |-> f1)
  **  ((&((first_pre)  # "queue" ->ₛ "last")) # Ptr  |-> l2)
  **  (sllseg f1 l1 xs )
  **  ((&((l1)  # "list" ->ₛ "data")) # Int  |-> value)
  **  ((&((l1)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (sllseg next l2 rest )
  **  ((&((l2)  # "list" ->ₛ "data")) # Int  |-> sv2)
  **  ((&((l2)  # "list" ->ₛ "next")) # Ptr  |-> sn2)
.

(*----- Function sentinel_splice_client -----*)

Definition sentinel_splice_client_safety_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (first: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) (PreH7 : ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre ))) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "second" ) )) # Ptr  |->_)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (Queue first (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ ((n_pre + m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre + m_pre )) ”
.

Definition sentinel_splice_client_entail_wit_1 := 
(
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((app ((@nil Z)) (xs))) ((app ((@nil Z)) (ys)))) )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full left_pre n_pre xs )
  **  ((( &( "second" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ” 
  &&  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ”
  &&  ((( &( "second" ) )) # Ptr  |->_)
  **  (Queue retval (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
) \/
(
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((app ((@nil Z)) (xs))) ((app ((@nil Z)) (ys)))) )
|--
  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ”
  &&  (Queue retval (app (xs) (ys)) )
).

Definition sentinel_splice_client_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((app ((@nil Z)) (xs))) ((app ((@nil Z)) (ys)))) )
|--
  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ”
.

Definition sentinel_splice_client_entail_wit_1_split_goal_spatial := 
forall (m_pre: Z) (n_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((app ((@nil Z)) (xs))) ((app ((@nil Z)) (ys)))) )
|--
  (Queue retval (app (xs) (ys)) )
.

Definition sentinel_splice_client_return_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (retval = (n_pre + m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (0 <= m_pre)) (PreH4 : ((n_pre + m_pre ) <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = m_pre)) (PreH7 : ((Zlength (old)) = (n_pre + m_pre ))) (PreH8 : ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre ))) ,
  (IntArray.full out_pre (n_pre + m_pre ) (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
|--
  “ (retval = (n_pre + m_pre )) ”
  &&  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) (app (xs) (ys)) )
.

Definition sentinel_splice_client_partial_solve_wit_1 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
  &&  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
.

Definition sentinel_splice_client_partial_solve_wit_2 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (@nil Z) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
  &&  (Queue retval (@nil Z) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
.

Definition sentinel_splice_client_partial_solve_wit_3_pure := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval_2 (@nil Z) )
  **  ((( &( "second" ) )) # Ptr  |-> retval_2)
  **  (Queue retval (@nil Z) )
  **  ((( &( "first" ) )) # Ptr  |-> retval)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ”
.

Definition sentinel_splice_client_partial_solve_wit_3_aux := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval_2 (@nil Z) )
  **  (Queue retval (@nil Z) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
  &&  (Queue retval (@nil Z) )
  **  (IntArray.full left_pre n_pre xs )
  **  (Queue retval_2 (@nil Z) )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
.

Definition sentinel_splice_client_partial_solve_wit_3 := sentinel_splice_client_partial_solve_wit_3_pure -> sentinel_splice_client_partial_solve_wit_3_aux.

Definition sentinel_splice_client_partial_solve_wit_4_pure := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((@nil Z)) (xs)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (Queue retval_2 (@nil Z) )
  **  ((( &( "second" ) )) # Ptr  |-> retval_2)
  **  ((( &( "first" ) )) # Ptr  |-> retval)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (ys)) = m_pre) ”
.

Definition sentinel_splice_client_partial_solve_wit_4_aux := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval (app ((@nil Z)) (xs)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (Queue retval_2 (@nil Z) )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= m_pre) ” 
  &&  “ (m_pre <= 10000) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
  &&  (Queue retval_2 (@nil Z) )
  **  (IntArray.full right_pre m_pre ys )
  **  (Queue retval (app ((@nil Z)) (xs)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
.

Definition sentinel_splice_client_partial_solve_wit_4 := sentinel_splice_client_partial_solve_wit_4_pure -> sentinel_splice_client_partial_solve_wit_4_aux.

Definition sentinel_splice_client_partial_solve_wit_5 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) ,
  (Queue retval_2 (app ((@nil Z)) (ys)) )
  **  (IntArray.full right_pre m_pre ys )
  **  (Queue retval (app ((@nil Z)) (xs)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
  &&  (Queue retval (app ((@nil Z)) (xs)) )
  **  (Queue retval_2 (app ((@nil Z)) (ys)) )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
.

Definition sentinel_splice_client_partial_solve_wit_6_pure := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (first: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) (PreH7 : ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre ))) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Ptr  |-> left_pre)
  **  ((( &( "right" ) )) # Ptr  |-> right_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "second" ) )) # Ptr  |->_)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (Queue first (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= (n_pre + m_pre )) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ”
.

Definition sentinel_splice_client_partial_solve_wit_6_aux := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (first: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (0 <= m_pre)) (PreH3 : ((n_pre + m_pre ) <= 10000)) (PreH4 : ((Zlength (xs)) = n_pre)) (PreH5 : ((Zlength (ys)) = m_pre)) (PreH6 : ((Zlength (old)) = (n_pre + m_pre ))) (PreH7 : ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre ))) ,
  (Queue first (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
|--
  “ (0 <= (n_pre + m_pre )) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ” 
  &&  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ”
  &&  (Queue first (app (xs) (ys)) )
  **  (IntArray.full out_pre (n_pre + m_pre ) old )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
.

Definition sentinel_splice_client_partial_solve_wit_6 := sentinel_splice_client_partial_solve_wit_6_pure -> sentinel_splice_client_partial_solve_wit_6_aux.

Definition sentinel_splice_client_partial_solve_wit_7 := 
forall (out_pre: Z) (m_pre: Z) (right_pre: Z) (n_pre: Z) (left_pre: Z) (old: (@list Z)) (ys: (@list Z)) (xs: (@list Z)) (first: Z) (retval: Z) (PreH1 : (retval = (n_pre + m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (0 <= m_pre)) (PreH4 : ((n_pre + m_pre ) <= 10000)) (PreH5 : ((Zlength (xs)) = n_pre)) (PreH6 : ((Zlength (ys)) = m_pre)) (PreH7 : ((Zlength (old)) = (n_pre + m_pre ))) (PreH8 : ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre ))) ,
  (Queue first (@nil Z) )
  **  (IntArray.full out_pre (n_pre + m_pre ) (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
|--
  “ (retval = (n_pre + m_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ ((n_pre + m_pre ) <= 10000) ” 
  &&  “ ((Zlength (xs)) = n_pre) ” 
  &&  “ ((Zlength (ys)) = m_pre) ” 
  &&  “ ((Zlength (old)) = (n_pre + m_pre )) ” 
  &&  “ ((Zlength ((app (xs) (ys)))) = (n_pre + m_pre )) ”
  &&  (Queue first (@nil Z) )
  **  (IntArray.full out_pre (n_pre + m_pre ) (app (xs) (ys)) )
  **  (IntArray.full left_pre n_pre xs )
  **  (IntArray.full right_pre m_pre ys )
.

Module Type VC_Correct.

Include sll_Strategy_Correct.

Axiom proof_of_queue_create_return_wit_1 : queue_create_return_wit_1.
Axiom proof_of_queue_create_partial_solve_wit_1 : queue_create_partial_solve_wit_1.
Axiom proof_of_queue_create_partial_solve_wit_2 : queue_create_partial_solve_wit_2.
Axiom proof_of_queue_put_entail_wit_1 : queue_put_entail_wit_1.
Axiom proof_of_queue_put_return_wit_1 : queue_put_return_wit_1.
Axiom proof_of_queue_put_partial_solve_wit_1 : queue_put_partial_solve_wit_1.
Axiom proof_of_queue_get_entail_wit_1 : queue_get_entail_wit_1.
Axiom proof_of_queue_get_return_wit_1 : queue_get_return_wit_1.
Axiom proof_of_queue_get_partial_solve_wit_1 : queue_get_partial_solve_wit_1.
Axiom proof_of_queue_empty_entail_wit_1 : queue_empty_entail_wit_1.
Axiom proof_of_queue_empty_return_wit_1 : queue_empty_return_wit_1.
Axiom proof_of_queue_empty_return_wit_2 : queue_empty_return_wit_2.
Axiom proof_of_queue_dispose_entail_wit_1 : queue_dispose_entail_wit_1.
Axiom proof_of_queue_dispose_return_wit_1 : queue_dispose_return_wit_1.
Axiom proof_of_queue_dispose_partial_solve_wit_1 : queue_dispose_partial_solve_wit_1.
Axiom proof_of_queue_dispose_partial_solve_wit_2 : queue_dispose_partial_solve_wit_2.
Axiom proof_of_queue_fill_safety_wit_1 : queue_fill_safety_wit_1.
Axiom proof_of_queue_fill_safety_wit_2 : queue_fill_safety_wit_2.
Axiom proof_of_queue_fill_entail_wit_1 : queue_fill_entail_wit_1.
Axiom proof_of_queue_fill_entail_wit_2 : queue_fill_entail_wit_2.
Axiom proof_of_queue_fill_entail_wit_3 : queue_fill_entail_wit_3.
Axiom proof_of_queue_fill_return_wit_1 : queue_fill_return_wit_1.
Axiom proof_of_queue_fill_partial_solve_wit_1 : queue_fill_partial_solve_wit_1.
Axiom proof_of_queue_fill_partial_solve_wit_2 : queue_fill_partial_solve_wit_2.
Axiom proof_of_queue_drain_safety_wit_1 : queue_drain_safety_wit_1.
Axiom proof_of_queue_drain_safety_wit_2 : queue_drain_safety_wit_2.
Axiom proof_of_queue_drain_entail_wit_1 : queue_drain_entail_wit_1.
Axiom proof_of_queue_drain_entail_wit_2 : queue_drain_entail_wit_2.
Axiom proof_of_queue_drain_entail_wit_3 : queue_drain_entail_wit_3.
Axiom proof_of_queue_drain_entail_wit_4 : queue_drain_entail_wit_4.
Axiom proof_of_queue_drain_return_wit_1 : queue_drain_return_wit_1.
Axiom proof_of_queue_drain_partial_solve_wit_1 : queue_drain_partial_solve_wit_1.
Axiom proof_of_queue_drain_partial_solve_wit_2 : queue_drain_partial_solve_wit_2.
Axiom proof_of_queue_drain_partial_solve_wit_3 : queue_drain_partial_solve_wit_3.
Axiom proof_of_queue_splice_entail_wit_1 : queue_splice_entail_wit_1.
Axiom proof_of_queue_splice_entail_wit_2 : queue_splice_entail_wit_2.
Axiom proof_of_queue_splice_return_wit_1 : queue_splice_return_wit_1.
Axiom proof_of_queue_splice_return_wit_2 : queue_splice_return_wit_2.
Axiom proof_of_queue_splice_partial_solve_wit_1 : queue_splice_partial_solve_wit_1.
Axiom proof_of_queue_splice_partial_solve_wit_2 : queue_splice_partial_solve_wit_2.
Axiom proof_of_queue_splice_partial_solve_wit_3 : queue_splice_partial_solve_wit_3.
Axiom proof_of_queue_splice_partial_solve_wit_4 : queue_splice_partial_solve_wit_4.
Axiom proof_of_sentinel_splice_client_safety_wit_1 : sentinel_splice_client_safety_wit_1.
Axiom proof_of_sentinel_splice_client_entail_wit_1 : sentinel_splice_client_entail_wit_1.
Axiom proof_of_sentinel_splice_client_return_wit_1 : sentinel_splice_client_return_wit_1.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_1 : sentinel_splice_client_partial_solve_wit_1.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_2 : sentinel_splice_client_partial_solve_wit_2.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_3_pure : sentinel_splice_client_partial_solve_wit_3_pure.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_3 : sentinel_splice_client_partial_solve_wit_3.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_4_pure : sentinel_splice_client_partial_solve_wit_4_pure.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_4 : sentinel_splice_client_partial_solve_wit_4.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_5 : sentinel_splice_client_partial_solve_wit_5.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_6_pure : sentinel_splice_client_partial_solve_wit_6_pure.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_6 : sentinel_splice_client_partial_solve_wit_6.
Axiom proof_of_sentinel_splice_client_partial_solve_wit_7 : sentinel_splice_client_partial_solve_wit_7.

End VC_Correct.
