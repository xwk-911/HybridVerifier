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


(* One step toward the root, retaining the complete owned tree. *)
Definition Outer (c : Ctx) : Ctx :=
  match c with Top => Top | FromLeft outer _ _ | FromRight outer _ _ => outer end.
Definition UpTree (c : Ctx) (t : Tree) : Tree :=
  match c with
  | Top => t
  | FromLeft _ id sibling => Branch id t sibling
  | FromRight _ id sibling => Branch id sibling t
  end.

(* The current focus accounts for the unexported suffix of the original path. *)
Definition PathPosition (initial : Ctx) (initial_size : Z)
    (current : Ctx) (current_size index length : Z) : Prop :=
  length = Depth initial + 1 /\
  length - index = Depth current + 1 /\
  Total current current_size = Total initial initial_size /\
  sublist index length (CountPath initial initial_size) =
    CountPath current current_size.

Definition Sibling (c : Ctx) : Tree :=
  match c with Top => Empty | FromLeft _ _ sibling | FromRight _ _ sibling => sibling end.
