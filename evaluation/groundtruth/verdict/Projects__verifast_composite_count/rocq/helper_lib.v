Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbench.Projects.verifast_composite_count.rocq Require Import spec_lib math_audit.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Fixpoint Subtree(root parent:Z)(t:Tree){struct t}:Assertion:=match t with
 |Empty=>“root=0” &&emp
 |Branch id l r=>“root=id /\ root<>0” &&
  &(root # "node" ->ₛ "left") # Ptr |->Root l ** &(root # "node" ->ₛ "right") # Ptr |->Root r **
  &(root # "node" ->ₛ "parent") # Ptr |->parent ** &(root # "node" ->ₛ "count") # Int |->Size t **
  Subtree(Root l)root l **Subtree(Root r)root r end.
Fixpoint Above(child parent count:Z)(c:Ctx){struct c}:Assertion:=match c with
 |Top=>“parent=0” &&emp
 |FromLeft outer id sibling=>“parent=id /\ parent<>0” &&
  &(parent # "node" ->ₛ "left") # Ptr |->child ** &(parent # "node" ->ₛ "right") # Ptr |->Root sibling **
  &(parent # "node" ->ₛ "parent") # Ptr |->Parent outer ** &(parent # "node" ->ₛ "count") # Int |->(1+count+Size sibling) **
  Subtree(Root sibling)parent sibling **Above parent(Parent outer)(1+count+Size sibling)outer
 |FromRight outer id sibling=>“parent=id /\ parent<>0” &&
  &(parent # "node" ->ₛ "left") # Ptr |->Root sibling ** &(parent # "node" ->ₛ "right") # Ptr |->child **
  &(parent # "node" ->ₛ "parent") # Ptr |->Parent outer ** &(parent # "node" ->ₛ "count") # Int |->(1+count+Size sibling) **
  Subtree(Root sibling)parent sibling **Above parent(Parent outer)(1+count+Size sibling)outer end.
Definition View(root:Z)(c:Ctx)(t:Tree):Assertion:=Subtree root(Parent c)t **Above root(Parent c)(Size t)c.
