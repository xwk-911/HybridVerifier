Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition Edge := (Z * Z)%type.
Definition Graph := list Edge.
Definition Vertex (count x : Z) : Prop := 0 <= x < count.
Record Matching (edges : Graph) (prefix right : Z) (pairs : list Edge) : Prop := {
  matching_edges : Forall (fun e => In e edges /\
    Vertex prefix (fst e) /\ Vertex right (snd e)) pairs;
  matching_left_unique : NoDup (map fst pairs);
  matching_right_unique : NoDup (map snd pairs)
}.
Definition Maximum (edges : Graph) (prefix right : Z)
    (pairs : list Edge) : Prop :=
  Matching edges prefix right pairs /\
  forall other, Matching edges prefix right other ->
    (length other <= length pairs)%nat.
Definition MaximumAnswer (left right : Z) (edges : Graph) (answer : Z) : Prop :=
  0 <= answer /\ exists pairs,
    Maximum edges left right pairs /\ answer = Z.of_nat (length pairs).
