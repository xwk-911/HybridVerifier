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
Definition Opened(nodes:Z)(tree:Tree):Assertion:=match tree with
 |Empty=>emp
 |Node index key col l r=>“0<=index /\ index<=2147483647 /\ -2147483648<=key<=2147483647 /\ 0<=col<=1” &&
  NodeFields nodes index key col(Root l)(Root r) **HeapTree nodes l **HeapTree nodes r end.

Lemma pool_step nodes fresh limit:fresh<limit->
 Pool nodes fresh limit=EmptySlot nodes fresh **Pool nodes(fresh+1)limit.
Proof.
 intros H;unfold Pool.
 replace(Z.to_nat(limit-fresh))with(S(Z.to_nat(limit-(fresh+1))))by lia.
 reflexivity.
Qed.
Lemma heap_open nodes tree:Present tree->HeapTree nodes tree=
 “0<=Root tree /\Root tree<=2147483647 /\ -2147483648<=Key tree<=2147483647 /\0<=Color tree<=1” &&
 NodeFields nodes(Root tree)(Key tree)(Color tree)(Root(Left tree))(Root(Right tree)) **
 HeapTree nodes(Left tree) **HeapTree nodes(Right tree).
Proof. intros H;destruct tree;[contradiction|reflexivity]. Qed.
Lemma heap_negative nodes tree:Root tree<0->HeapTree nodes tree|--“tree=Empty” &&emp.
Proof.
 intros H;destruct tree;cbn[Root HeapTree]in *;Intros;entailer!;lia.
Qed.
Lemma heap_close nodes tree:Present tree->
 “0<=Root tree /\Root tree<=2147483647 /\ -2147483648<=Key tree<=2147483647 /\0<=Color tree<=1” &&
 NodeFields nodes(Root tree)(Key tree)(Color tree)(Root(Left tree))(Root(Right tree)) **
 HeapTree nodes(Left tree) **HeapTree nodes(Right tree)|--HeapTree nodes tree.
Proof. intros H;rewrite(heap_open nodes tree H);entailer!. Qed.

(* Removed cells are still owned. Their values may be forgotten; neither their
   storage nor their count is discarded. *)
Fixpoint RetiredSlots(nodes:Z)(indices:list Z):Assertion:=match indices with
 |nil=>emp|index::rest=>EmptySlot nodes index **RetiredSlots nodes rest end.
Definition Retired(nodes count:Z):Assertion:=
 EX indices:list Z,“Zlength indices=count” &&RetiredSlots nodes indices.
Definition RootRemainder(nodes:Z)(tree:Tree):Assertion:=match tree with
 |Empty=>emp
 |Node index key col l r=>“0<=index /\index<=2147483647 /\ -2147483648<=key<=2147483647 /\0<=col<=1” &&
 NodeFields nodes index key col(Root l)(Root r) **HeapTree nodes r end.
Fixpoint HeapContext(nodes:Z)(path:LeftPath)(hole:Z):Assertion:=match path with
 |Top=>emp
 |Step index key col r outer=>“0<=index /\index<=2147483647 /\ -2147483648<=key<=2147483647 /\0<=col<=1” &&
 NodeFields nodes index key col hole(Root r) **HeapTree nodes r **HeapContext nodes outer index end.
(* Empty ghost marker lets the native invariant matcher bind a focus tree
   before matching its opened field addresses. It owns no runtime storage. *)
Definition CursorTag(tree:Tree):Assertion:=emp.
