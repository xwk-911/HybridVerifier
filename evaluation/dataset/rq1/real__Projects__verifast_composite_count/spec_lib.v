Require Import Coq.ZArith.ZArith Coq.Lists.List.
Local Open Scope Z_scope.
Inductive Tree:=Empty|Branch:Z->Tree->Tree->Tree.
Fixpoint Size(t:Tree):Z:=match t with Empty=>0|Branch _ l r=>1+Size l+Size r end.
Definition Root(t:Tree):Z:=match t with Empty=>0|Branch id _ _=>id end.
Inductive Ctx:=Top|FromLeft:Ctx->Z->Tree->Ctx|FromRight:Ctx->Z->Tree->Ctx.
Definition Parent(c:Ctx):Z:=match c with Top=>0|FromLeft _ id _|FromRight _ id _=>id end.
Fixpoint Depth(c:Ctx):Z:=match c with Top=>0|FromLeft outer _ _|FromRight outer _ _=>1+Depth outer end.
Fixpoint Total(c:Ctx)(size:Z):Z:=match c with Top=>size|FromLeft outer _ sibling|FromRight outer _ sibling=>Total outer(1+size+Size sibling)end.
Fixpoint CountPath(c:Ctx)(size:Z):list Z:=match c with Top=>size::nil
 |FromLeft outer _ sibling|FromRight outer _ sibling=>size::CountPath outer(1+size+Size sibling)end.
Definition Fits(c:Ctx)(size:Z):Prop:=0<=size /\ Total c size<=10000.
