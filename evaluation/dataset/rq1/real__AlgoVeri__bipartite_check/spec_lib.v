Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition Edge(edges:list(Z*Z))(u v:Z):Prop:=In(u,v)edges.
Definition Vertex(n v:Z):Prop:=0<=v<n.
Definition GraphEdges(us vs:list Z):list(Z*Z):=combine us vs.
Definition Vertices(n:Z):list Z:=map Z.of_nat(seq 0(Z.to_nat n)).
Definition Inputs(n:Z)(us vs:list Z):Prop:=
 Zlength us=Zlength vs /\Forall(Vertex n)us /\Forall(Vertex n)vs.
Definition Proper(n:Z)(edges:list(Z*Z))(bits:list bool):Prop:=
 Zlength bits=n /\forall u v,Edge edges u v->Vertex n u /\Vertex n v /\Znth u bits false<>Znth v bits false.
Definition Bipartite(n:Z)(edges:list(Z*Z)):Prop:=exists bits,Proper n edges bits.
Definition BitsFrom(n:Z)(f:Z->bool):list bool:=map f(Vertices n).
Definition BoolColors(n:Z)(colors:list Z):list bool:=BitsFrom n(fun v=>Z.eqb(Znth v colors 0)1).
Definition BipartiteAnswer(n:Z)(us vs colors:list Z)(result:Z):Prop:=
 (result=1 /\Proper n(GraphEdges us vs)(BoolColors n colors))\/
 (result=0 /\~Bipartite n(GraphEdges us vs)).


(* Internal mathematical summaries for adjacency construction and BFS. *)
Definition ConstantValues (xs : list Z) (value : Z) : Prop :=
  forall i, 0 <= i < Zlength xs -> Znth i xs 0 = value.

Definition UndirectedPrefix (us vs : list Z) (k a b : Z) : Prop :=
  exists e, 0 <= e < k /\
    ((Znth e us 0 = a /\ Znth e vs 0 = b) \/
     (Znth e us 0 = b /\ Znth e vs 0 = a)).

Definition MatrixPrefix (n : Z) (us vs matrix : list Z) (k : Z) : Prop :=
  Zlength matrix = n*n /\
  forall a b, Vertex n a -> Vertex n b ->
    (Znth (a*n+b) matrix 0 = 0 \/ Znth (a*n+b) matrix 0 = 1) /\
    (Znth (a*n+b) matrix 0 = 1 <-> UndirectedPrefix us vs k a b).

Definition UndirectedEdge (us vs : list Z) (a b : Z) : Prop :=
  Edge (GraphEdges us vs) a b \/ Edge (GraphEdges us vs) b a.

Definition ColoringState (n : Z) (us vs colors : list Z) (ok : Z) : Prop :=
  Zlength colors = n /\
  (forall a, Vertex n a -> -1 <= Znth a colors 0 <= 1) /\
  (ok = 0 \/ ok = 1) /\
  (ok = 0 -> ~ Bipartite n (GraphEdges us vs)) /\
  (Bipartite n (GraphEdges us vs) ->
    exists bits, Proper n (GraphEdges us vs) bits /\
      forall a, Vertex n a -> 0 <= Znth a colors 0 ->
        Znth a bits false = Z.eqb (Znth a colors 0) 1).

Definition ColoredPrefix (colors : list Z) (s : Z) : Prop :=
  forall a, 0 <= a < s -> 0 <= Znth a colors 0.

Definition ClosedVertex (n : Z) (us vs colors : list Z) (ok a : Z) : Prop :=
  forall b, Vertex n b -> UndirectedEdge us vs a b ->
    0 <= Znth b colors 0 /\
    (ok = 1 -> Znth a colors 0 <> Znth b colors 0).

Definition AllColoredClosed (n : Z) (us vs colors : list Z) (ok : Z) : Prop :=
  forall a, Vertex n a -> 0 <= Znth a colors 0 ->
    ClosedVertex n us vs colors ok a.

Definition QueueVertices (n : Z) (colors queue : list Z) (t : Z) : Prop :=
  Zlength queue = t /\ NoDup queue /\
  forall j, 0 <= j < t ->
    Vertex n (Znth j queue 0) /\ 0 <= Znth (Znth j queue 0) colors 0.

Definition PendingClosed (n : Z) (us vs colors queue : list Z)
    (ok h t : Z) : Prop :=
  forall a, Vertex n a -> 0 <= Znth a colors 0 ->
    (~ In a (sublist h t queue)) -> ClosedVertex n us vs colors ok a.

Definition ScanningClosed (n : Z) (us vs colors queue : list Z)
    (ok h t x y : Z) : Prop :=
  (forall a, Vertex n a -> 0 <= Znth a colors 0 -> a <> x ->
    (~ In a (sublist h t queue)) -> ClosedVertex n us vs colors ok a) /\
  (forall b, 0 <= b < y -> UndirectedEdge us vs x b ->
    0 <= Znth b colors 0 /\
    (ok = 1 -> Znth x colors 0 <> Znth b colors 0)).
