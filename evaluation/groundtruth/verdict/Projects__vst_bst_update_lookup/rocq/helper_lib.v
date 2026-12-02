Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbench.Projects.vst_bst_update_lookup.rocq Require Import spec_lib.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Fixpoint Heap(p:Z)(t:Tree){struct t}:Assertion:=match t with
 |BEmpty=>“p=0” &&emp
 |BNode k v l r=>EX(lp rp:Z),“p<>0” &&
   &(p # "tree" ->ₛ "key") # Int |->k ** &(p # "tree" ->ₛ "value") # Ptr |->v **
   &(p # "tree" ->ₛ "left") # Ptr |->lp ** &(p # "tree" ->ₛ "right") # Ptr |->rp **Heap lp l **Heap rp r end.
Definition Box(box:Z)(t:Tree):Assertion:=EX(p:Z),box # Ptr |->p **Heap p t.
Fixpoint BFrame(root cursor:Z)(c:BContext){struct c}:Assertion:=match c with
 |BTop=>“root=cursor” &&emp
 |BLeft box node k v sibling_ptr sibling outer=>“and (node<>0)(cursor=&(node # "tree" ->ₛ "left"))” &&
   (BFrame root box outer **box # Ptr |->node ** &(node # "tree" ->ₛ "key") # Int |->k **
    &(node # "tree" ->ₛ "value") # Ptr |->v ** &(node # "tree" ->ₛ "right") # Ptr |->sibling_ptr **Heap sibling_ptr sibling)
 |BRight box node k v sibling_ptr sibling outer=>“and (node<>0)(cursor=&(node # "tree" ->ₛ "right"))” &&
   (BFrame root box outer **box # Ptr |->node ** &(node # "tree" ->ₛ "key") # Int |->k **
    &(node # "tree" ->ₛ "value") # Ptr |->v ** &(node # "tree" ->ₛ "left") # Ptr |->sibling_ptr **Heap sibling_ptr sibling)end.
