(* Mathematical boundary of the upstream simple directed-capacity graph.
   Feasible and optimal flows are ordinary nonnegative directed flows; skew
   flows are an internal representation used by the residual-matrix proof. *)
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
Definition Divergence(nodes:list Z)(net:Network)(x:Z):Z:=ZSum nodes(net x).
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
Definition Skew(nodes:list Z)(net:Network):Prop:=
  forall x y,In x nodes->In y nodes->net x y = -net y x.
Definition NetFeasible(nodes:list Z)(cap:Network)(s t:Z)(net:Network):Prop:=
  Skew nodes net /\(forall x y,In x nodes->In y nodes->net x y<=cap x y) /\
  (forall x,In x nodes->x<>s->x<>t->Divergence nodes net x=0).
Definition Directed(net:Network):Network:=fun x y=>Z.max(net x y)0.
Definition NetOf(f:Network):Network:=fun x y=>f x y-f y x.
Definition Residual(cap net:Network):Network:=fun x y=>cap x y-net x y.
Definition CutFlux(nodes:list Z)(net:Network)(inside:Z->bool):Z:=
  ZSum nodes(fun x=>if inside x then
    ZSum nodes(fun y=>if inside y then 0 else net x y)else 0).
Definition CutClosed(nodes:list Z)(cap net:Network)(inside:Z->bool):Prop:=
  forall x y,In x nodes->In y nodes->inside x=true->inside y=false->Residual cap net x y=0.

Definition Indicator(x y:Z):Z:=if Z.eq_dec x y then 1 else 0.
Definition Push(net:Network)(x y amount:Z):Network:=fun u v=>
  net u v+amount*(Indicator u x*Indicator v y-Indicator u y*Indicator v x).
Definition Admissible(nodes:list Z)(cap net:Network):Prop:=
  Skew nodes net /\forall x y,In x nodes->In y nodes->net x y<=cap x y.
Fixpoint PositiveBackPath(cap net:Network)(amount:Z)(vertices:list Z):Prop:=
  match vertices with
  | y::((x::tail)as rest)=>amount<=Residual cap net x y /\PositiveBackPath cap net amount rest
  | _=>True
  end.
Fixpoint AugmentBack(net:Network)(amount:Z)(vertices:list Z):Network:=
  match vertices with
  | y::((x::tail)as rest)=>AugmentBack(Push net x y amount)amount rest
  | _=>net
  end.

Fixpoint Bottleneck(cap net:Network)(vertices:list Z):Z:=
  match vertices with
  | y::((x::tail)as rest)=>Z.min(Residual cap net x y)(Bottleneck cap net rest)
  | _=>9223372036854775807
  end.
Fixpoint ScanMinimum(cap net:Network)(initial:Z)(vertices:list Z):Z:=
  match vertices with
  | y::((x::tail)as rest)=>ScanMinimum cap net(Z.min initial(Residual cap net x y))rest
  | _=>initial
  end.
