Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Sorting.Permutation.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.

Definition MinusOnes (n : Z) : list Z := repeat (-1) (Z.to_nat n).
Definition Cell (n : Z) (r : list Z) (x y : Z) : Z := Znth (x*n+y) r 0.
Definition ResidualBounds (n : Z) (r : list Z) : Prop :=
  Zlength r = n*n /\
  forall x y, Vertex n x -> Vertex n y -> 0 <= Cell n r x y <= 200000.

Definition CapacityPrefix (n : Z) (us vs cs : list Z) (i : Z) (r : list Z) : Prop :=
  Zlength r = n*n /\
  forall x y, Vertex n x -> Vertex n y ->
    Cell n r x y = Capacity (firstn (Z.to_nat i) us)
      (firstn (Z.to_nat i) vs) (firstn (Z.to_nat i) cs) x y.

(* The residual matrix represents a feasible flow, including antiparallel arcs. *)
Definition ResidualFlow (n s t : Z) (us vs cs r : list Z) (value : Z) : Prop :=
  ResidualBounds n r /\ 0 <= value <= 100000000000 /\
  exists f : Network,
    Feasible (Vertices n) (Capacity us vs cs) s t f /\
    Balance (Vertices n) f s = value /\
    forall x y, Vertex n x -> Vertex n y ->
      Cell n r x y = Capacity us vs cs x y - f x y + f y x.

(* The initialized queue is exactly the discovered set. Its order supplies
   a strictly decreasing rank along parent links, hence a simple root path. *)
Definition SearchTree (n s : Z) (r p queue : list Z) : Prop :=
  Zlength p = n /\ 1 <= Zlength queue <= n /\ NoDup queue /\
  Forall (Vertex n) queue /\ Znth 0 queue 0 = s /\ Znth s p 0 = s /\
  (forall z, Vertex n z ->
    ((Znth z p 0 = -1 /\ ~ In z queue) \/
     (0 <= Znth z p 0 < n /\ In z queue))) /\
  (forall j, 1 <= j < Zlength queue ->
    exists k, 0 <= k < j /\
      Znth (Znth j queue 0) p 0 = Znth k queue 0 /\
      0 < Cell n r (Znth k queue 0) (Znth j queue 0)).

Definition ClosedRows (n : Z) (r p queue : list Z) (h : Z) : Prop :=
  forall j z, 0 <= j < h -> Vertex n z ->
    0 < Cell n r (Znth j queue 0) z -> In z queue.

Definition BfsState (n s : Z) (r p queue : list Z) (h qt : Z) : Prop :=
  SearchTree n s r p queue /\ Zlength queue = qt /\
  0 <= h <= qt /\ ClosedRows n r p queue h.

Definition BfsScan (n s : Z) (r p queue : list Z) (h qt x y : Z) : Prop :=
  SearchTree n s r p queue /\ Zlength queue = qt /\
  1 <= h <= qt /\ 0 <= y <= n /\ x = Znth (h-1) queue 0 /\
  ClosedRows n r p queue (h-1) /\
  (forall z, 0 <= z < y -> 0 < Cell n r x z -> In z queue).

(* Paths are listed backwards, from the sink to the source. *)
Definition ParentRoute (n s t : Z) (r p path : list Z) : Prop :=
  2 <= Zlength path <= n /\ NoDup path /\ Forall (Vertex n) path /\
  Znth 0 path 0 = t /\ Znth (Zlength path-1) path 0 = s /\
  (forall j, 0 <= j < Zlength path-1 ->
    Znth (Znth j path 0) p 0 = Znth (j+1) path 0 /\
    0 < Cell n r (Znth (j+1) path 0) (Znth j path 0)).

Definition Bottleneck (n : Z) (r path : list Z) (k a : Z) : Prop :=
  0 < a <= 9223372036854775807 /\
  (forall j, 0 <= j < k ->
    a <= Cell n r (Znth (j+1) path 0) (Znth j path 0)) /\
  (k = 0 /\ a = 9223372036854775807 \/
   exists j, 0 <= j < k /\
     a = Cell n r (Znth (j+1) path 0) (Znth j path 0)).

Definition BottleneckState (n s t : Z) (r p : list Z) (y a : Z) : Prop :=
  exists path k, ParentRoute n s t r p path /\
    0 <= k < Zlength path /\ y = Znth k path 0 /\
    Bottleneck n r path k a.

Definition EdgeCount (path : list Z) (k x y : Z) : Z :=
  ZSum (map Z.of_nat (seq 0 (Z.to_nat k)))
    (fun j => if (Z.eqb x (Znth (j+1) path 0) &&
                    Z.eqb y (Znth j path 0))%bool then 1 else 0).

Definition AugmentState (n s t : Z) (us vs cs r p : list Z)
    (value y a : Z) : Prop :=
  ResidualBounds n r /\ 0 < a <= 200000 /\
  exists original path k,
    ResidualFlow n s t us vs cs original value /\
    ParentRoute n s t original p path /\
    Bottleneck n original path (Zlength path-1) a /\
    0 <= k < Zlength path /\ y = Znth k path 0 /\
    (forall x z, Vertex n x -> Vertex n z ->
      Cell n r x z = Cell n original x z -
        a * EdgeCount path k x z + a * EdgeCount path k z x).
