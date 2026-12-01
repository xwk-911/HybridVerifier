Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib.
Require Import Coq.ZArith.ZArith Coq.Lists.List.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.

(* Equivalent systems have exactly the same binary solutions. *)
Definition GFEquivalent (rows cols : Z) (mm bb a b : list Z) : Prop :=
  forall x, Zlength x = cols -> Binary x ->
    (SourceSolution rows cols mm bb x <-> SourceSolution rows cols a b x).
Definition GFLeading (cols : Z) (a : list Z) (r p : Z) : Prop :=
  0 <= p < cols /\ Znth (r*cols+p) a 0 = 1 /\
  forall j, 0 <= j < p -> Znth (r*cols+j) a 0 = 0.
Definition GFUnitPivot (rows cols : Z) (a : list Z) (r p : Z) : Prop :=
  GFLeading cols a r p /\
  forall s, 0 <= s < rows -> s <> r -> Znth (s*cols+p) a 0 = 0.
Definition GFReduced (rows cols : Z) (a : list Z) (k t : Z) : Prop :=
  0 <= k <= rows /\ 0 <= t <= cols /\
  (forall r, 0 <= r < k -> exists p, 0 <= p < t /\ GFUnitPivot rows cols a r p) /\
  (forall r j, k <= r < rows -> 0 <= j < t -> Znth (r*cols+j) a 0 = 0).
Definition GFState (rows cols : Z) (mm bb a b : list Z) (k t : Z) : Prop :=
  Inputs rows cols mm bb /\ Zlength a = rows*cols /\ Zlength b = rows /\
  Binary a /\ Binary b /\ GFEquivalent rows cols mm bb a b /\
  GFReduced rows cols a k t.
Definition GFColumnZero (cols : Z) (a : list Z) (lo hi p : Z) : Prop :=
  forall r, lo <= r < hi -> Znth (r*cols+p) a 0 = 0.
Definition GFSearch (rows cols : Z) (a : list Z) (k p found : Z) : Prop :=
  (found = -1 /\ GFColumnZero cols a k rows p) \/
  (k <= found < rows /\ Znth (found*cols+p) a 0 = 1).

(* A partially exchanged pair of rows, including the equal-row case. *)
Definition GFSwapPrefix (rows cols : Z) (old a : list Z) (k p stop : Z) : Prop :=
  Zlength a = rows*cols /\ Binary a /\
  forall r j, 0 <= r < rows -> 0 <= j < cols ->
    Znth (r*cols+j) a 0 =
      if Z.ltb j stop then
        if Z.eq_dec r k then Znth (p*cols+j) old 0
        else if Z.eq_dec r p then Znth (k*cols+j) old 0
        else Znth (r*cols+j) old 0
      else Znth (r*cols+j) old 0.
Definition GFEliminating (rows cols : Z) (mm bb a b : list Z) (k p done : Z) : Prop :=
  GFState rows cols mm bb a b k p /\
  Znth (k*cols+p) a 0 = 1 /\
  forall r, 0 <= r < done -> r <> k -> Znth (r*cols+p) a 0 = 0.
(* The right-hand side is updated only after this partial row addition. *)
Definition GFXorPrefix (rows cols : Z) (old a : list Z) (k r start stop : Z) : Prop :=
  Zlength a = rows*cols /\ Binary a /\
  forall s j, 0 <= s < rows -> 0 <= j < cols ->
    Znth (s*cols+j) a 0 =
      if Z.eq_dec s r then
        if andb (Z.leb start j) (Z.ltb j stop)
        then Z.lxor (Znth (r*cols+j) old 0) (Znth (k*cols+j) old 0)
        else Znth (s*cols+j) old 0
      else Znth (s*cols+j) old 0.
Definition GFZeroRow (cols : Z) (a : list Z) (r : Z) : Prop :=
  forall j, 0 <= j < cols -> Znth (r*cols+j) a 0 = 0.
Definition GFFinal (rows cols : Z) (mm bb a b : list Z) : Prop :=
  Inputs rows cols mm bb /\ Zlength a = rows*cols /\ Zlength b = rows /\
  Binary a /\ Binary b /\ GFEquivalent rows cols mm bb a b /\
  forall r, 0 <= r < rows ->
    GFZeroRow cols a r \/ exists p, GFUnitPivot rows cols a r p.
Definition GFZeroList (s : list Z) : Prop :=
  forall j, 0 <= j < Zlength s -> Znth j s 0 = 0.
Definition GFRowChoice (cols : Z) (a : list Z) (r p : Z) : Prop :=
  (p = -1 /\ GFZeroRow cols a r) \/ GFLeading cols a r p.
(* Each processed nonzero row sets its unique pivot coordinate; all other
   coordinates, including free variables, remain zero. *)
Definition GFExtracted (rows cols : Z) (a b s : list Z) (done : Z) : Prop :=
  Zlength s = cols /\ Binary s /\
  (forall r, 0 <= r < done -> GFZeroRow cols a r -> Znth r b 0 = 0) /\
  forall j, 0 <= j < cols ->
    (exists r, 0 <= r < done /\ GFLeading cols a r j /\ Znth j s 0 = Znth r b 0) \/
    ((forall r, 0 <= r < done -> ~ GFLeading cols a r j) /\ Znth j s 0 = 0).
