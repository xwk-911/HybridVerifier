Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.
Definition Valid (parent ranks : list Z) : Prop :=
 Zlength parent=Zlength ranks /\
 forall i,0<=i<Zlength parent ->
 let p:=Znth i parent 0 in
 0<=p<Zlength parent /\ 0<=Znth i ranks 0<Zlength parent /\
 (p<>i -> Znth i ranks 0<Znth p ranks 0).
Definition OuterGuard (parent ranks : list Z) (i : Z) : bool :=
 (0<=?i)&&(i<?Zlength parent)&&(i<?Zlength ranks)&&(Znth i ranks 0<?Zlength parent).
Definition InnerGuard (parent ranks : list Z) (i : Z) : bool :=
 let p:=Znth i parent 0 in
 negb(p=?i)&&(0<=?p)&&(p<?Zlength ranks)&&(Znth p ranks 0<?Zlength parent)&&
 (Znth i ranks 0<?Znth p ranks 0).
Fixpoint FindFuel (fuel : nat) (parent ranks : list Z) (i : Z) : Z :=
 match fuel with O=>i | S fuel =>
 if OuterGuard parent ranks i && InnerGuard parent ranks i
 then FindFuel fuel parent ranks (Znth i parent 0) else i end.
Definition Representative (parent ranks : list Z) (i : Z) : Z := FindFuel (length parent) parent ranks i.
Definition Stable (original current ranks : list Z) : Prop :=
 forall j,0<=j<Zlength original ->Representative current ranks j=Representative original ranks j.

(* A cursor belongs to the tree whose root is [root]. *)
Definition RootRepresentative (parent ranks : list Z) (cursor root : Z) : Prop :=
 Representative parent ranks cursor = root /\
 Znth root parent 0 = root.
