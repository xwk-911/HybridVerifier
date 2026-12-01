Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition Edge(edges:list(Z*Z))(u v:Z):Prop:=In(u,v)edges.


Definition Vertex(n v:Z):Prop:=0<=v<n.


Definition GraphWF(n:Z)(edges:list(Z*Z)):Prop:=
 forall u v,Edge edges u v->Vertex n u /\Vertex n v.


Definition GraphEdges(us vs:list Z):list(Z*Z):=combine us vs.


Definition Vertices(n:Z):list Z:=map Z.of_nat(seq 0(Z.to_nat n)).


Definition pair_eq_dec(a b:Z*Z):{a=b}+{a<>b}.
Proof. decide equality;apply Z.eq_dec. Defined.

(* The indexed source definitions are retained literally at the public boundary. *)


Definition Inputs(n:Z)(us vs:list Z):Prop:=
 Zlength us=Zlength vs /\Forall(Vertex n)us /\Forall(Vertex n)vs.


Definition Neighbors(edges:list(Z*Z))(u:Z):list Z:=
 map snd(filter(fun uv=>Z.eqb(fst uv)u)edges).



Definition Zeros(n:Z):list Z:=repeat 0(Z.to_nat n).


Definition EdgePrefix(us vs:list Z)(count:Z):list(Z*Z):=
 GraphEdges(sublist 0 count us)(sublist 0 count vs).


Definition Matrix(n:Z)(edges:list(Z*Z))(values:list Z):Prop:=
 Zlength values=n*n /\forall x y,Vertex n x->Vertex n y->
 Znth(x*n+y)values 0=if in_dec pair_eq_dec(x,y)edges then 1 else 0.


Definition EmptyInts:list Z:=nil.


Definition Unseen(count:Z):list Z:=repeat(-1)(Z.to_nat count).

Definition SymEdges(edges:list(Z*Z)):list(Z*Z):=
 flat_map(fun uv=>[uv;(snd uv,fst uv)])edges.
Definition UGraph(us vs:list Z):list(Z*Z):=SymEdges(GraphEdges us vs).
Definition UPrefix(us vs:list Z)(count:Z):list(Z*Z):=SymEdges(EdgePrefix us vs count).
Definition MatrixBuilt(n:Z)(us vs:list Z)(count:Z)(matrix:list Z):Prop:=Matrix n(UPrefix us vs count)matrix.
Definition ColorCode(bit:bool):Z:=if bit then 1 else 0.
Definition Proper(n:Z)(edges:list(Z*Z))(bits:list bool):Prop:=
 Zlength bits=n /\forall u v,Edge edges u v->Vertex n u /\Vertex n v /\Znth u bits false<>Znth v bits false.
Definition Bipartite(n:Z)(edges:list(Z*Z)):Prop:=exists bits,Proper n edges bits.
Definition Assigned(colors:list Z)(v:Z):Prop:=0<=Znth v colors 0.
Definition ColorRange(n:Z)(colors:list Z):Prop:=Zlength colors=n /\forall v,Vertex n v->-1<=Znth v colors 0<=1.
Definition Agrees(n:Z)(bits:list bool)(colors:list Z):Prop:=
 forall v,Vertex n v->Assigned colors v->Znth v colors 0=ColorCode(Znth v bits false).
Definition Extendible(n:Z)(edges:list(Z*Z))(colors:list Z):Prop:=
 Bipartite n edges->exists bits,Proper n edges bits /\Agrees n bits colors.
Definition Closed(n:Z)(edges:list(Z*Z))(colors:list Z):Prop:=
 forall u v,Vertex n u->Vertex n v->Edge edges u v->Assigned colors u->Assigned colors v.
Definition Checked(ok:Z)(colors:list Z)(u v:Z):Prop:=
 Assigned colors v /\(ok=1->Znth u colors 0<>Znth v colors 0).
Definition Complete(n:Z)(edges:list(Z*Z))(ok:Z)(colors:list Z):Prop:=
 ColorRange n colors /\Extendible n edges colors /\((ok=0 /\~Bipartite n edges)\/ok=1) /\
 Closed n edges colors /\(ok=1->forall u v,Vertex n u->Vertex n v->Edge edges u v->Assigned colors u->Znth u colors 0<>Znth v colors 0).
Definition PrefixDone(seed:Z)(colors:list Z):Prop:=forall v,0<=v<seed->Assigned colors v.
Definition Outer(n:Z)(edges:list(Z*Z))(seed ok:Z)(colors:list Z):Prop:=Complete n edges ok colors /\PrefixDone seed colors.
Definition BitsFrom(n:Z)(f:Z->bool):list bool:=map f(Vertices n).
Definition FlipUnseen(n:Z)(bits:list bool)(colors:list Z):list bool:=
 BitsFrom n(fun v=>if Z.ltb(Znth v colors 0)0 then negb(Znth v bits false)else Znth v bits false).
Definition BoolColors(n:Z)(colors:list Z):list bool:=BitsFrom n(fun v=>Z.eqb(Znth v colors 0)1).
Definition Paint(colors:list Z)(y value:Z):list Z:=replace_Znth y value colors.
Definition Opposite(colors:list Z)(x y:Z):list Z:=Paint colors y(1-Znth x colors 0).
Definition BipartiteAnswer(n:Z)(us vs colors:list Z)(result:Z):Prop:=
 (result=1 /\Proper n(GraphEdges us vs)(BoolColors n colors))\/
 (result=0 /\~Bipartite n(GraphEdges us vs)).
Record Component(n:Z)(edges:list(Z*Z))(seed base_ok:Z)(base queue colors:list Z)(ok:Z):Prop:={
 comp_range:ColorRange n colors;
 comp_extend:Extendible n edges colors;
 comp_flag:(ok=0 /\~Bipartite n edges)\/ok=1;
 comp_base:Outer n edges seed base_ok base;
 comp_ok:ok<=base_ok;
 comp_old:forall v,Vertex n v->Assigned base v->Znth v colors 0=Znth v base 0;
 comp_seen:forall v,Vertex n v->(Assigned colors v<->Assigned base v \/In v queue);
 comp_nodup:NoDup queue;
 comp_valid:Forall(Vertex n)queue;
 comp_fresh:forall v,In v queue->~Assigned base v;
 comp_seed:In seed queue
}.
Definition Processed(n:Z)(edges:list(Z*Z))(head ok:Z)(queue colors:list Z):Prop:=
 forall i,0<=i<head->forall v,Vertex n v->Edge edges(Znth i queue 0)v->Checked ok colors(Znth i queue 0)v.
Definition RowClosed(n:Z)(edges:list(Z*Z))(x upto ok:Z)(colors:list Z):Prop:=
 forall v,Vertex n v->v<upto->Edge edges x v->Checked ok colors x v.
Definition LoopState(n:Z)(us vs:list Z)(seed base_ok:Z)(base:list Z)(head ok:Z)(queue colors matrix:list Z):Prop:=
 Matrix n(UGraph us vs)matrix /\Component n(UGraph us vs)seed base_ok base queue colors ok /\
 0<=head<=Zlength queue /\Processed n(UGraph us vs)head ok queue colors.
Definition RowState(n:Z)(us vs:list Z)(seed base_ok:Z)(base:list Z)(head x upto ok:Z)(queue colors matrix:list Z):Prop:=
 Matrix n(UGraph us vs)matrix /\Component n(UGraph us vs)seed base_ok base queue colors ok /\
 1<=head<=Zlength queue /\x=Znth(head-1)queue 0 /\Processed n(UGraph us vs)(head-1)ok queue colors /\
 RowClosed n(UGraph us vs)x upto ok colors.
Definition OuterState(n:Z)(us vs:list Z)(seed ok:Z)(colors matrix:list Z):Prop:=
 Matrix n(UGraph us vs)matrix /\Outer n(UGraph us vs)seed ok colors.
Arguments comp_range {n edges seed base_ok base queue colors ok} _.
Arguments comp_extend {n edges seed base_ok base queue colors ok} _.
Arguments comp_flag {n edges seed base_ok base queue colors ok} _.
Arguments comp_base {n edges seed base_ok base queue colors ok} _.
Arguments comp_ok {n edges seed base_ok base queue colors ok} _.
Arguments comp_old {n edges seed base_ok base queue colors ok} _ _ _ _.
Arguments comp_seen {n edges seed base_ok base queue colors ok} _ _ _.
Arguments comp_nodup {n edges seed base_ok base queue colors ok} _.
Arguments comp_valid {n edges seed base_ok base queue colors ok} _.
Arguments comp_fresh {n edges seed base_ok base queue colors ok} _ _ _.
Arguments comp_seed {n edges seed base_ok base queue colors ok} _.
