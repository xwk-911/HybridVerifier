Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition Queue(q:Z)(xs:list Z):Assertion:=
 EX(first last sentinel_value sentinel_next:Z),
 &(q # "queue" ->ₛ "first") # Ptr |->first **
 &(q # "queue" ->ₛ "last") # Ptr |->last **sllseg first last xs **
 &(last # "list" ->ₛ "data") # Int |->sentinel_value **
 &(last # "list" ->ₛ "next") # Ptr |->sentinel_next.
