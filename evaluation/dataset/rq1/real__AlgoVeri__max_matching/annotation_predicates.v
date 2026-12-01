Require Import Coq.ZArith.ZArith Coq.Lists.List.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib operational.
Import ListNotations.
Local Open Scope Z_scope.

(* The matrix after inserting a prefix of the input edge list. *)
Definition AdjPrefix (left right : Z) (us vs : list Z)
    (done : Z) (a : list Z) : Prop :=
  Zlength a = left * right /\
  forall x y, Vertex left x -> Vertex right y ->
    (Znth (x * right + y) a 0 = 0 \/
     Znth (x * right + y) a 0 = 1) /\
    (Znth (x * right + y) a 0 = 1 <->
     exists k, 0 <= k < done /\ Znth k us 0 = x /\ Znth k vs 0 = y).

(* Convert the right-indexed representation to the public matching model. *)
Definition ArrayPairs (right : Z) (mr : list Z) : list Edge :=
  map (fun r => (Znth r mr 0, r))
    (filter (fun r => Z.leb 0 (Znth r mr 0))
      (map Z.of_nat (seq 0 (Z.to_nat right)))).

Definition MatchOpt (prefix right : Z) (us vs mr : list Z)
    (count : Z) : Prop :=
  Zlength mr = right /\
  (forall r, Vertex right r -> -1 <= Znth r mr 0 < prefix) /\
  Maximum (GraphEdges us vs) prefix right (ArrayPairs right mr) /\
  count = Z.of_nat (length (ArrayPairs right mr)).

(* A parent chain is an alternating simple path from the new left root.
   Its last right vertex may be matched (during search) or free (on success). *)
Definition ParentPath (root right : Z) (a mr parent path : list Z)
    (last : Z) : Prop :=
  0 < Zlength path /\
  NoDup path /\ NoDup (map (fun r => Znth r parent 0) path) /\
  Znth (Zlength path - 1) path 0 = last /\
  Znth (Znth 0 path 0) parent 0 = root /\
  (forall j, 0 <= j < Zlength path ->
    let r := Znth j path 0 in
    Vertex right r /\ 0 <= Znth r parent 0 <= root /\
    Znth (Znth r parent 0 * right + r) a 0 = 1) /\
  (forall j, 0 <= j < Zlength path - 1 ->
    0 <= Znth (Znth j path 0) mr 0 /\
    Znth (Znth j path 0) mr 0 =
      Znth (Znth (j + 1) path 0) parent 0).

Definition Discovered (root : Z) (mr seen : list Z) (x : Z) : Prop :=
  x = root \/ exists r, 0 <= r < Zlength mr /\
    Znth r seen 0 = 1 /\ Znth r mr 0 = x.

(* Discovered left vertices absent from the active stack are exhausted.
   Each active vertex has exhausted the prefix below its next-neighbor cursor. *)
Definition Search (root right : Z) (a mr seen parent sl sn : list Z)
    (top augment : Z) : Prop :=
  0 <= top <= root + 1 /\
  Zlength sl = top /\ Zlength sn = top /\ NoDup sl /\
  Zlength seen = right /\ Zlength parent = right /\
  (forall r, Vertex right r ->
    (Znth r seen 0 = 0 /\ Znth r parent 0 = -1) \/
    (Znth r seen 0 = 1 /\ exists path,
      ParentPath root right a mr parent path r /\
      forall j, 0 <= j < Zlength path -> Znth (Znth j path 0) seen 0 = 1)) /\
  (forall k, 0 <= k < top ->
    0 <= Znth k sl 0 <= root /\
    Discovered root mr seen (Znth k sl 0) /\
    0 <= Znth k sn 0 <= right) /\
  (forall x r, 0 <= x <= root -> Vertex right r ->
    Discovered root mr seen x ->
    Znth (x * right + r) a 0 = 1 -> Znth r seen 0 = 0 ->
    exists k, 0 <= k < top /\ Znth k sl 0 = x /\ Znth k sn 0 <= r) /\
  (augment = -1 \/
    (Vertex right augment /\ Znth augment seen 0 = 1 /\
     Znth augment mr 0 = -1)).

(* During a flip, a suffix of one fixed augmenting path has been assigned
   to its parents; the unmodified prefix still contains the old matching.
   The boundary may temporarily contain two copies of one left vertex. *)
Definition FlipState (root right : Z) (us vs a current parent : list Z)
    (endpoint remaining count : Z) : Prop :=
  exists base path k,
    MatchOpt root right us vs base count /\
    ParentPath root right a base parent path endpoint /\
    Znth endpoint base 0 = -1 /\
    Zlength path <= root + 1 /\ 0 <= k <= Zlength path /\
    ((k = 0 /\ remaining = -1) \/
     (0 < k /\ remaining = Znth (k - 1) path 0)) /\
    Zlength parent = right /\ Zlength current = right /\
    (forall r, Vertex right r ->
      ((exists j, k <= j < Zlength path /\ Znth j path 0 = r) ->
        Znth r current 0 = Znth r parent 0) /\
      ((forall j, k <= j < Zlength path -> Znth j path 0 <> r) ->
        Znth r current 0 = Znth r base 0)).

Definition SearchOutcome (root right : Z) (us vs a mr parent : list Z)
    (endpoint count : Z) : Prop :=
  (endpoint = -1 /\ MatchOpt (root + 1) right us vs mr count) \/
  (Vertex right endpoint /\
    FlipState root right us vs a mr parent endpoint endpoint count).

(* The scan returns the last old partner in the inspected prefix, or -1. *)
Definition PartnerScan (mr : list Z) (x upto found : Z) : Prop :=
  -1 <= found < upto /\
  (found = -1 -> forall r, 0 <= r < upto -> Znth r mr 0 <> x) /\
  (0 <= found -> Znth found mr 0 = x /\
    forall r, 0 <= r < upto -> Znth r mr 0 = x -> r <= found).
