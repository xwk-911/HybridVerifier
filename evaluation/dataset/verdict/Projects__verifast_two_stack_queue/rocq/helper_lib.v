Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Definition Stack (p : addr) (xs : list Z) : Assertion :=
  EX head, &(p # "stack" ->ₛ "head") # Ptr |-> head ** sll head xs.

Definition QueuePair(front back:Z)(xs:list Z):Assertion:=
 EX(fronts backs:list Z),“xs=app fronts(rev backs)” &&Stack front fronts **Stack back backs.
