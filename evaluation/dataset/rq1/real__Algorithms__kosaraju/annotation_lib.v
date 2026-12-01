Require Export PVbench.Algorithms.kosaraju.rocq.spec_lib.
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Sorting.Permutation.
From AUXLib Require Import ListLib.
From GraphLib Require Import graph_basic reachable_basic.
Local Open Scope Z_scope.
Import ListNotations.

Definition vertex_list (n : Z) := map Z.of_nat (seq 0 (Z.to_nat n)).
Definition marked (vis : list Z) (v : Z) := Znth v vis 0 = 1.
Definition binary_marks (n : Z) (vis : list Z) : Prop :=
  Zlength vis = n /\ forall v, 0 <= v < n ->
    Znth v vis 0 = 0 \/ Znth v vis 0 = 1.

(* A reverse DFS forest: visited vertices are predecessor closed. The
   finishing order orders distinct components along original graph edges. *)
Definition reverse_forest (g : AdjGraph) (vis fin : list Z) (t : Z) : Prop :=
  binary_marks (adj_verts g) vis /\ Zlength fin = t /\
  0 <= t <= adj_verts g /\ NoDup fin /\
  (forall v, In v fin -> adj_vvalid g v) /\
  (forall v, adj_vvalid g v -> (marked vis v <-> In v fin)) /\
  (forall u v, adj_vvalid g u -> adj_vvalid g v ->
     step g u v -> marked vis v -> marked vis u) /\
  (forall i j, 0 <= i < t -> 0 <= j < t ->
     step g (Znth i fin 0) (Znth j fin 0) ->
     ~ mutually_reachable g (Znth i fin 0) (Znth j fin 0) -> i < j).

Definition reverse_csr (g : AdjGraph) (col row : list Z) : Prop :=
  Zlength row = adj_verts g + 1 /\ m_of row = Zlength col /\
  csr_lo 0 row = 0 /\
  (forall v, adj_vvalid g v -> 0 <= csr_lo v row <= csr_hi v row /\
      csr_hi v row <= m_of row) /\
  (forall j, 0 <= j < m_of row -> adj_vvalid g (Znth j col 0)) /\
  (forall u v, adj_vvalid g u -> adj_vvalid g v ->
    (step g u v <->
       exists j, csr_lo v row <= j < csr_hi v row /\ Znth j col 0 = u)).

Definition component_order (g : AdjGraph) (order : list Z) : Prop :=
  Permutation order (vertex_list (adj_verts g)) /\
  (forall i j, 0 <= i < adj_verts g -> 0 <= j < adj_verts g ->
     step g (Znth i order 0) (Znth j order 0) ->
     ~ mutually_reachable g (Znth i order 0) (Znth j order 0) -> j < i).

Definition component_prefix (g : AdjGraph) (order : list Z) (k : Z)
    (vis sid : list Z) : Prop :=
  component_order g order /\ 0 <= k <= adj_verts g /\
  binary_marks (adj_verts g) vis /\ Zlength sid = adj_verts g /\
  (forall v, adj_vvalid g v ->
     (marked vis v <-> exists i, 0 <= i < k /\
        mutually_reachable g v (Znth i order 0))) /\
  (forall v, adj_vvalid g v -> marked vis v ->
    adj_vvalid g (Znth v sid 0) /\ mutually_reachable g v (Znth v sid 0)) /\
  (forall u v, adj_vvalid g u -> adj_vvalid g v ->
    marked vis u -> marked vis v ->
    (Znth u sid 0 = Znth v sid 0 <-> mutually_reachable g u v)).

Definition zero_prefix (l : list Z) (k : Z) : Prop :=
  forall i, 0 <= i < k -> Znth i l 0 = 0.
Definition visited_prefix (vis : list Z) (k : Z) : Prop :=
  forall i, 0 <= i < k -> marked vis i.
Definition reverse_copy (fin dst : list Z) (n k : Z) : Prop :=
  forall i, 0 <= i < k -> Znth i dst 0 = Znth (n - 1 - i) fin 0.

Definition edge_count (col : list Z) (j v : Z) : Z :=
  Z.of_nat (length (filter (Z.eqb v) (sublist 0 j col))).
Definition count_prefix (col counts : list Z) (m n j : Z) : Prop :=
  0 <= j <= m /\ Zlength counts = n + 1 /\
  forall v, 0 <= v < n -> Znth v counts 0 = edge_count col j v.
Definition degree_offsets (col row : list Z) (m n : Z) : Prop :=
  Zlength row = n + 1 /\ Znth 0 row 0 = 0 /\ Znth n row 0 = m /\
  forall v, 0 <= v < n ->
    0 <= Znth v row 0 /\
    Znth (v + 1) row 0 = Znth v row 0 + edge_count col m v /\
    Znth (v + 1) row 0 <= m.
Definition offsets_prefix (col row pos : list Z) (m n k total : Z) : Prop :=
  0 <= k <= n /\ 0 <= total <= m /\
  (forall v, 0 <= v < k ->
     Znth v row 0 = Znth v pos 0 /\ 0 <= Znth v row 0 <= total /\
     Znth v row 0 + edge_count col m v =
       (if Z.eq_dec (v + 1) k then total else Znth (v + 1) row 0)) /\
  (forall v, k <= v < n -> Znth v row 0 = edge_count col m v) /\
  total = Z.of_nat (length (filter (fun v => v <? k) (sublist 0 m col))).

(* The destination of the jth edge is the next unused slot in its
   endpoint's reverse adjacency block. *)
Definition transpose_prefix (fcol frow rcol rrow pos : list Z)
    (n m done : Z) : Prop :=
  degree_offsets fcol rrow m n /\ 0 <= done <= m /\
  (forall v, 0 <= v < n ->
    Znth v pos 0 = Znth v rrow 0 + edge_count fcol done v /\
    Znth v rrow 0 <= Znth v pos 0 <= Znth (v + 1) rrow 0) /\
  (forall u j, 0 <= u < n -> csr_lo u frow <= j < csr_hi u frow ->
    j < done ->
    Znth (Znth (Znth j fcol 0) rrow 0 + edge_count fcol j (Znth j fcol 0))
         rcol 0 = u).
