(* Native array states. Each predicate is a definition, not an assumed
   transition; generated VC fields must establish every state change. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib search_model.
Import ListNotations.
Local Open Scope Z_scope.

Definition Zeros(n:Z):list Z:=repeat 0(Z.to_nat n).
Definition Unseen(n:Z):list Z:=repeat(-1)(Z.to_nat n).
Definition ZeroNet:Network:=fun _ _=>0.
Definition MatrixOf(n:Z)(values:list Z):Network:=fun x y=>Znth(x*n+y)values 0.
Definition ParentOf(parents:list Z):Z->Z:=fun x=>Znth x parents(-1).
Definition MatrixBounds(n:Z)(values:list Z):Prop:=
  Zlength values=n*n /\Forall(fun c=>0<=c<=200000)values.
Definition ResidualArray(n:Z)(cap net:Network)(values:list Z):Prop:=
  Zlength values=n*n /\forall x y,Vertex n x->Vertex n y->MatrixOf n values x y=Residual cap net x y.
Definition BuildState(n:Z)(us vs cs:list Z)(upto:Z)(values:list Z):Prop:=
  Zlength values=n*n /\Forall(fun c=>0<=c<=100000)values /\
  forall x y,Vertex n x->Vertex n y->MatrixOf n values x y=
    Capacity(sublist 0 upto us)(sublist 0 upto vs)(sublist 0 upto cs)x y.
Definition OuterState(n s t:Z)(us vs cs values:list Z)(value:Z):Prop:=
  MatrixBounds n values /\0<=value<=100000*n /\exists net,
    NetFeasible(Vertices n)(Capacity us vs cs)s t net /\
    ResidualArray n(Capacity us vs cs)net values /\Divergence(Vertices n)net s=value.
Definition SearchState(n s:Z)(values parents queue:list Z)(head:Z):Prop:=
  Zlength parents=n /\Forall(fun p=>-1<=p<n)parents /\
  BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue /\
  0<=head<=Zlength queue /\
  forall i,0<=i<head->RowClosed(Vertices n)(MatrixOf n values)queue(Znth i queue 0).
Definition SearchSnapshot(n s:Z)(values parents queue:list Z):Prop:=
  exists head,SearchState n s values parents queue head /\0<=head<Zlength queue.
Definition RowState(n s:Z)(values parents queue:list Z)(head x upto:Z):Prop:=
  SearchState n s values parents queue(head-1) /\1<=head<=Zlength queue /\
  Znth(head-1)queue 0=x /\0<=upto<=n /\
  forall y,0<=y<upto->0<MatrixOf n values x y->In y queue.
Definition PushReady(n s:Z)(values parents queue:list Z)(head x y:Z):Prop:=
  RowState n s values parents(queue++[y])head x(y+1).
Definition MinimumState(n s t:Z)(values parents queue:list Z)(cursor amount:Z):Prop:=
  BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue /\
  exists path k,BackChain(MatrixOf n values)(ParentOf parents)s t path /\incl path(Vertices n) /\
    0<=k<Zlength path /\cursor=Znth k path 0 /\
    amount=ScanMinimum(MatrixOf n values)ZeroNet 9223372036854775807(firstn(S(Z.to_nat k))path).
Definition Ready(n s t:Z)(values parents queue:list Z)(amount:Z):Prop:=
  BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue /\
  exists path,BackChain(MatrixOf n values)(ParentOf parents)s t path /\incl path(Vertices n) /\
    amount=Bottleneck(MatrixOf n values)ZeroNet path.
Definition AugmentState(n s t:Z)(us vs cs base parents queue:list Z)(value amount:Z)
    (current:list Z)(cursor:Z):Prop:=
  MatrixBounds n current /\exists net path k,
    NetFeasible(Vertices n)(Capacity us vs cs)s t net /\
    ResidualArray n(Capacity us vs cs)net base /\Divergence(Vertices n)net s=value /\
    BackChain(MatrixOf n base)(ParentOf parents)s t path /\incl path(Vertices n) /\
    amount=Bottleneck(MatrixOf n base)ZeroNet path /\
    0<=k<Zlength path /\cursor=Znth k path 0 /\
    ResidualArray n(Capacity us vs cs)
      (AugmentBack net amount(firstn(S(Z.to_nat k))path))current.
Definition HalfState(n s t:Z)(us vs cs base parents queue:list Z)(value amount:Z)
    (current:list Z)(cursor:Z):Prop:=exists before,
  AugmentState n s t us vs cs base parents queue value amount before cursor /\
  current=replace_Znth(ParentOf parents cursor*n+cursor)
    (MatrixOf n before(ParentOf parents cursor)cursor-amount)before.
