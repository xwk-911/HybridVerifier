Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition Vertex(n x:Z):Prop:=0<=x<n.
Definition Vertices(n:Z):list Z:=map Z.of_nat(seq 0(Z.to_nat n)).
Definition Network:=Z->Z->Z.
Fixpoint ZSum(xs:list Z)(f:Z->Z):Z:=
  match xs with []=>0|x::tail=>f x+ZSum tail f end.
Definition Capacity(us vs cs:list Z):Network:=fun x y=>
  fold_right(fun e total=>let '(u,(v,c)):=e in
    if (Z.eqb x u && Z.eqb y v)%bool then c+total else total)0(combine us(combine vs cs)).
Definition Inputs(n s t:Z)(us vs cs:list Z):Prop:=
  0<n<=1000 /\Vertex n s /\Vertex n t /\s<>t /\
  length us=length vs /\length us=length cs /\
  Forall(Vertex n)us /\Forall(Vertex n)vs /\Forall(fun c=>0<=c<=100000)cs /\
  NoDup(combine us vs).
Definition Balance(nodes:list Z)(f:Network)(x:Z):Z:=
  ZSum nodes(fun y=>f x y-f y x).
Definition Feasible(nodes:list Z)(cap:Network)(s t:Z)(f:Network):Prop:=
  (forall x y,In x nodes->In y nodes->0<=f x y<=cap x y) /\
  (forall x,In x nodes->x<>s->x<>t->Balance nodes f x=0).
Definition MaximumValue(nodes:list Z)(cap:Network)(s t value:Z):Prop:=
  exists f,Feasible nodes cap s t f /\Balance nodes f s=value /\
    forall other,Feasible nodes cap s t other->Balance nodes other s<=value.
Definition Answer(n s t:Z)(us vs cs:list Z)(value:Z):Prop:=
  MaximumValue(Vertices n)(Capacity us vs cs)s t value.
