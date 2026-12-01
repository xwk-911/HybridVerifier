Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export operational.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition NodeFields(nodes index key col left right:Z):Assertion:=
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "val") # Int |->key **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "red") # Int |->col **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "left") # Int |->left **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "right") # Int |->right.
Definition EmptySlot(nodes index:Z):Assertion:=
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "val") # Int |->_ **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "red") # Int |->_ **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "left") # Int |->_ **
 &(((nodes+index*sizeof("RBNode"))) # "RBNode" ->ₛ "right") # Int |->_ .
Fixpoint Slots(nodes start:Z)(count:nat):Assertion:=match count with
 |O=>emp|S rest=>EmptySlot nodes start **Slots nodes(start+1)rest end.
Definition Pool(nodes start limit:Z):Assertion:=Slots nodes start(Z.to_nat(limit-start)).
Fixpoint HeapTree(nodes:Z)(tree:Tree):Assertion:=match tree with
 |Empty=>emp
 |Node index key col l r=>“0<=index /\ index<=2147483647 /\ -2147483648<=key<=2147483647 /\ 0<=col<=1” &&
  NodeFields nodes index key col(Root l)(Root r) **HeapTree nodes l **HeapTree nodes r end.
Fixpoint RetiredSlots(nodes:Z)(indices:list Z):Assertion:=match indices with
 |nil=>emp|index::rest=>EmptySlot nodes index **RetiredSlots nodes rest end.
Definition Retired(nodes count:Z):Assertion:=
 EX indices:list Z,“Zlength indices=count” &&RetiredSlots nodes indices.
