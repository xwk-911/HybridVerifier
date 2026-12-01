Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Definition Zeros (n:Z) : list Z := repeat 0 (Z.to_nat n).
Definition GraphEdges (us vs:list Z) : Graph := combine us vs.
Definition Inputs (left right:Z) (us vs:list Z) : Prop :=
  Zlength us=Zlength vs /\ Forall (Vertex left) us /\ Forall (Vertex right) vs.
Definition Answer (left right:Z) (us vs:list Z) (result:Z) : Prop :=
  MaximumAnswer left right (GraphEdges us vs) result.
