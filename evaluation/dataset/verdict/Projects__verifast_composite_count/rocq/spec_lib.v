Require Import Coq.ZArith.ZArith Coq.Lists.List.
Local Open Scope Z_scope.
Inductive Tree:=Empty|Branch:Z->Tree->Tree->Tree.
Fixpoint Size(t:Tree):Z:=match t with Empty=>0|Branch _ l r=>1+Size l+Size r end.
Definition Root(t:Tree):Z:=match t with Empty=>0|Branch id _ _=>id end.
Inductive Ctx:=Top|FromLeft:Ctx->Z->Tree->Ctx|FromRight:Ctx->Z->Tree->Ctx.
Definition Parent(c:Ctx):Z:=match c with Top=>0|FromLeft _ id _|FromRight _ id _=>id end.
Definition Outer(c:Ctx):Ctx:=match c with Top=>Top|FromLeft outer _ _|FromRight outer _ _=>outer end.
Definition Sibling(c:Ctx):Tree:=match c with Top=>Empty|FromLeft _ _ t|FromRight _ _ t=>t end.
Definition Up(c:Ctx)(t:Tree):Tree:=match c with Top=>t|FromLeft _ id r=>Branch id t r|FromRight _ id l=>Branch id l t end.
Fixpoint Depth(c:Ctx):Z:=match c with Top=>0|FromLeft outer _ _|FromRight outer _ _=>1+Depth outer end.
Fixpoint Total(c:Ctx)(size:Z):Z:=match c with Top=>size|FromLeft outer _ sibling|FromRight outer _ sibling=>Total outer(1+size+Size sibling)end.
Fixpoint CountPath(c:Ctx)(size:Z):list Z:=match c with Top=>size::nil
 |FromLeft outer _ sibling|FromRight outer _ sibling=>size::CountPath outer(1+size+Size sibling)end.
Definition Fits(c:Ctx)(size:Z):Prop:=0<=size /\ Total c size<=10000.
Definition HasParent(c:Ctx)(result:Z):Prop:=result=match c with Top=>0|_=>1 end.
Definition Shape(c:Ctx)(child parent left right:Z):Prop:=match c with
 |Top=>False
 |FromLeft _ id sibling=>parent=id /\ left=child /\ right=Root sibling
 |FromRight _ id sibling=>parent=id /\ right=child /\ left=Root sibling end.
