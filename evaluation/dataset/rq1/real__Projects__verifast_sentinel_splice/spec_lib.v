Require Import Coq.ZArith.ZArith Coq.Lists.List.

Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Import naive_C_Rules.
Local Open Scope sac.

(* The payload segment excludes the owned, zero-initialized sentinel. *)
Definition sentinel_queue (q : Z) (xs : list Z) : Assertion :=
  EX f t : Z,
    “ q <> 0 /\ t <> 0 ” &&
    &(q # "queue" ->ₛ "first") # Ptr |-> f **
    &(q # "queue" ->ₛ "last") # Ptr |-> t **
    sllseg f t xs **
    &(t # "list" ->ₛ "data") # Int |-> 0 **
    &(t # "list" ->ₛ "next") # Ptr |-> 0.
