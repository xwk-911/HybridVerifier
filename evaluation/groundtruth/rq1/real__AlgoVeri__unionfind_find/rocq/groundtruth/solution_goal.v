Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.spec_lib.
Local Open Scope sac.

(*----- Function algoveri_unionfind_find -----*)

Definition algoveri_unionfind_find_safety_wit_1 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (n_pre = (Zlength (pp)))) (PreH4 : (n_pre = (Zlength (rr)))) (PreH5 : (0 <= i_pre)) (PreH6 : (i_pre < n_pre)) (PreH7 : (Valid pp rr )) ,
  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_unionfind_find_safety_wit_2 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (PreH1 : (i_pre < 0)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (n_pre = (Zlength (pp)))) (PreH5 : (n_pre = (Zlength (rr)))) (PreH6 : (0 <= i_pre)) (PreH7 : (i_pre < n_pre)) (PreH8 : (Valid pp rr )) ,
  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ False ”
.

Definition algoveri_unionfind_find_safety_wit_3 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (PreH1 : (i_pre >= n_pre)) (PreH2 : (i_pre >= 0)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) ,
  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ False ”
.

Definition algoveri_unionfind_find_safety_wit_4 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (n_pre = (Zlength (pp)))) (PreH4 : (n_pre = (Zlength (rr)))) (PreH5 : (0 <= i_pre)) (PreH6 : (i_pre < n_pre)) (PreH7 : (Valid pp rr )) (PreH8 : (0 <= root)) (PreH9 : (root < n_pre)) (PreH10 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH11 : (i_pre < n_pre)) (PreH12 : (i_pre >= 0)) (PreH13 : (1 <= n_pre)) (PreH14 : (n_pre <= INT_MAX)) (PreH15 : (n_pre = (Zlength (pp)))) (PreH16 : (n_pre = (Zlength (rr)))) (PreH17 : (0 <= i_pre)) (PreH18 : (i_pre < n_pre)) (PreH19 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_unionfind_find_safety_wit_5 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : (0 > root)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (n_pre = (Zlength (pp)))) (PreH5 : (n_pre = (Zlength (rr)))) (PreH6 : (0 <= i_pre)) (PreH7 : (i_pre < n_pre)) (PreH8 : (Valid pp rr )) (PreH9 : (0 <= root)) (PreH10 : (root < n_pre)) (PreH11 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH12 : (i_pre < n_pre)) (PreH13 : (i_pre >= 0)) (PreH14 : (1 <= n_pre)) (PreH15 : (n_pre <= INT_MAX)) (PreH16 : (n_pre = (Zlength (pp)))) (PreH17 : (n_pre = (Zlength (rr)))) (PreH18 : (0 <= i_pre)) (PreH19 : (i_pre < n_pre)) (PreH20 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ False ”
.

Definition algoveri_unionfind_find_safety_wit_6 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : (root >= n_pre)) (PreH2 : (0 <= root)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) (PreH10 : (0 <= root)) (PreH11 : (root < n_pre)) (PreH12 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH13 : (i_pre < n_pre)) (PreH14 : (i_pre >= 0)) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= INT_MAX)) (PreH17 : (n_pre = (Zlength (pp)))) (PreH18 : (n_pre = (Zlength (rr)))) (PreH19 : (0 <= i_pre)) (PreH20 : (i_pre < n_pre)) (PreH21 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i_pre)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full parent_pre n_pre pp )
|--
  “ False ”
.

Definition algoveri_unionfind_find_safety_wit_7 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : (1 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (n_pre = (Zlength (pp)))) (PreH4 : (n_pre = (Zlength (rr)))) (PreH5 : (0 <= i_pre)) (PreH6 : (i_pre < n_pre)) (PreH7 : (Valid pp rr )) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= root_2)) (PreH11 : (root_2 < n_pre)) (PreH12 : ((Zlength (current)) = n_pre)) (PreH13 : (Valid current rr )) (PreH14 : (Stable pp current rr )) (PreH15 : (Root current root_2 )) (PreH16 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH17 : ((Representative (current) (rr) (i)) = root_2)) (PreH18 : ((Znth root pp 0) = root)) (PreH19 : (root < n_pre)) (PreH20 : (0 <= root)) (PreH21 : (1 <= n_pre)) (PreH22 : (n_pre <= INT_MAX)) (PreH23 : (n_pre = (Zlength (pp)))) (PreH24 : (n_pre = (Zlength (rr)))) (PreH25 : (0 <= i_pre)) (PreH26 : (i_pre < n_pre)) (PreH27 : (Valid pp rr )) (PreH28 : (0 <= root)) (PreH29 : (root < n_pre)) (PreH30 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH31 : (i_pre < n_pre)) (PreH32 : (i_pre >= 0)) (PreH33 : (1 <= n_pre)) (PreH34 : (n_pre <= INT_MAX)) (PreH35 : (n_pre = (Zlength (pp)))) (PreH36 : (n_pre = (Zlength (rr)))) (PreH37 : (0 <= i_pre)) (PreH38 : (i_pre < n_pre)) (PreH39 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full parent_pre n_pre current )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition algoveri_unionfind_find_safety_wit_8 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : (0 > i)) (PreH2 : (1 <= n_pre)) (PreH3 : (n_pre <= INT_MAX)) (PreH4 : (n_pre = (Zlength (pp)))) (PreH5 : (n_pre = (Zlength (rr)))) (PreH6 : (0 <= i_pre)) (PreH7 : (i_pre < n_pre)) (PreH8 : (Valid pp rr )) (PreH9 : (0 <= i)) (PreH10 : (i < n_pre)) (PreH11 : (0 <= root_2)) (PreH12 : (root_2 < n_pre)) (PreH13 : ((Zlength (current)) = n_pre)) (PreH14 : (Valid current rr )) (PreH15 : (Stable pp current rr )) (PreH16 : (Root current root_2 )) (PreH17 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH18 : ((Representative (current) (rr) (i)) = root_2)) (PreH19 : ((Znth root pp 0) = root)) (PreH20 : (root < n_pre)) (PreH21 : (0 <= root)) (PreH22 : (1 <= n_pre)) (PreH23 : (n_pre <= INT_MAX)) (PreH24 : (n_pre = (Zlength (pp)))) (PreH25 : (n_pre = (Zlength (rr)))) (PreH26 : (0 <= i_pre)) (PreH27 : (i_pre < n_pre)) (PreH28 : (Valid pp rr )) (PreH29 : (0 <= root)) (PreH30 : (root < n_pre)) (PreH31 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH32 : (i_pre < n_pre)) (PreH33 : (i_pre >= 0)) (PreH34 : (1 <= n_pre)) (PreH35 : (n_pre <= INT_MAX)) (PreH36 : (n_pre = (Zlength (pp)))) (PreH37 : (n_pre = (Zlength (rr)))) (PreH38 : (0 <= i_pre)) (PreH39 : (i_pre < n_pre)) (PreH40 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full parent_pre n_pre current )
|--
  “ False ”
.

Definition algoveri_unionfind_find_safety_wit_9 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= root_2)) (PreH13 : (root_2 < n_pre)) (PreH14 : ((Zlength (current)) = n_pre)) (PreH15 : (Valid current rr )) (PreH16 : (Stable pp current rr )) (PreH17 : (Root current root_2 )) (PreH18 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH19 : ((Representative (current) (rr) (i)) = root_2)) (PreH20 : ((Znth root pp 0) = root)) (PreH21 : (root < n_pre)) (PreH22 : (0 <= root)) (PreH23 : (1 <= n_pre)) (PreH24 : (n_pre <= INT_MAX)) (PreH25 : (n_pre = (Zlength (pp)))) (PreH26 : (n_pre = (Zlength (rr)))) (PreH27 : (0 <= i_pre)) (PreH28 : (i_pre < n_pre)) (PreH29 : (Valid pp rr )) (PreH30 : (0 <= root)) (PreH31 : (root < n_pre)) (PreH32 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH33 : (i_pre < n_pre)) (PreH34 : (i_pre >= 0)) (PreH35 : (1 <= n_pre)) (PreH36 : (n_pre <= INT_MAX)) (PreH37 : (n_pre = (Zlength (pp)))) (PreH38 : (n_pre = (Zlength (rr)))) (PreH39 : (0 <= i_pre)) (PreH40 : (i_pre < n_pre)) (PreH41 : (Valid pp rr )) ,
  ((( &( "parent" ) )) # Ptr  |-> parent_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full parent_pre n_pre current )
|--
  “ False ”
.

Definition algoveri_unionfind_find_entail_wit_1 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (PreH1 : (i_pre < n_pre)) (PreH2 : (i_pre >= 0)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre pp )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (i_pre)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (IntArray.full parent_pre n_pre pp )
.

Definition algoveri_unionfind_find_entail_wit_2 := 
(
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre pp )
|--
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= (Znth root pp 0)) ” 
  &&  “ ((Znth root pp 0) < n_pre) ” 
  &&  “ ((Representative (pp) (rr) ((Znth root pp 0))) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (IntArray.full parent_pre n_pre pp )
) \/
(
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  TT && emp 
|--
  “ ((Representative (pp) (rr) ((Znth root pp 0))) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Znth root pp 0) < n_pre) ” 
  &&  “ (0 <= (Znth root pp 0)) ”
  &&  emp
).

Definition algoveri_unionfind_find_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  ((Representative (pp) (rr) ((Znth root pp 0))) = (Representative (pp) (rr) (i_pre)))
.

Definition algoveri_unionfind_find_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  ((Znth root pp 0) < n_pre)
.

Definition algoveri_unionfind_find_entail_wit_2_split_goal_3 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (0 <= (Znth root pp 0))
.

Definition algoveri_unionfind_find_entail_wit_3 := 
(
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre pp )
|--
  EX (current: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Zlength (current)) = n_pre) ” 
  &&  “ (Valid current rr ) ” 
  &&  “ (Stable pp current rr ) ” 
  &&  “ (Root current root ) ” 
  &&  “ (root = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Representative (current) (rr) (i_pre)) = root) ” 
  &&  “ ((Znth root pp 0) = root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (IntArray.full parent_pre n_pre current )
) \/
(
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  TT && emp 
|--
  “ ((Representative (pp) (rr) (i_pre)) = root) ” 
  &&  “ (root = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (Root pp root ) ” 
  &&  “ (Stable pp pp rr ) ”
  &&  emp
).

Definition algoveri_unionfind_find_entail_wit_3_split_goal_1 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  ((Representative (pp) (rr) (i_pre)) = root)
.

Definition algoveri_unionfind_find_entail_wit_3_split_goal_2 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (root = (Representative (pp) (rr) (i_pre)))
.

Definition algoveri_unionfind_find_entail_wit_3_split_goal_3 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (Root pp root )
.

Definition algoveri_unionfind_find_entail_wit_3_split_goal_4 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) = root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (Stable pp pp rr )
.

Definition algoveri_unionfind_find_entail_wit_4 := 
(
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre (replace_Znth (i) (root_2) (current_2)) )
|--
  EX (current: (@list Z)) ,
  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= (Znth i current_2 0)) ” 
  &&  “ ((Znth i current_2 0) < n_pre) ” 
  &&  “ (0 <= root_2) ” 
  &&  “ (root_2 < n_pre) ” 
  &&  “ ((Zlength (current)) = n_pre) ” 
  &&  “ (Valid current rr ) ” 
  &&  “ (Stable pp current rr ) ” 
  &&  “ (Root current root_2 ) ” 
  &&  “ (root_2 = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Representative (current) (rr) ((Znth i current_2 0))) = root_2) ” 
  &&  “ ((Znth root pp 0) = root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (IntArray.full parent_pre n_pre current )
) \/
(
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  TT && emp 
|--
  “ ((Representative ((replace_Znth (i) (root_2) (current_2))) (rr) ((Znth i current_2 0))) = root_2) ” 
  &&  “ (Root (replace_Znth (i) (root_2) (current_2)) root_2 ) ” 
  &&  “ (Stable pp (replace_Znth (i) (root_2) (current_2)) rr ) ” 
  &&  “ (Valid (replace_Znth (i) (root_2) (current_2)) rr ) ” 
  &&  “ ((Zlength ((replace_Znth (i) (root_2) (current_2)))) = n_pre) ” 
  &&  “ ((Znth i current_2 0) < n_pre) ” 
  &&  “ (0 <= (Znth i current_2 0)) ”
  &&  emp
).

Definition algoveri_unionfind_find_entail_wit_4_split_goal_1 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  ((Representative ((replace_Znth (i) (root_2) (current_2))) (rr) ((Znth i current_2 0))) = root_2)
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_2 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (Root (replace_Znth (i) (root_2) (current_2)) root_2 )
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_3 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (Stable pp (replace_Znth (i) (root_2) (current_2)) rr )
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_4 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (Valid (replace_Znth (i) (root_2) (current_2)) rr )
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_5 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  ((Zlength ((replace_Znth (i) (root_2) (current_2)))) = n_pre)
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_6 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  ((Znth i current_2 0) < n_pre)
.

Definition algoveri_unionfind_find_entail_wit_4_split_goal_7 := 
forall (n_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current_2: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current_2 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current_2)) = n_pre)) (PreH16 : (Valid current_2 rr )) (PreH17 : (Stable pp current_2 rr )) (PreH18 : (Root current_2 root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current_2) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (0 <= (Znth i current_2 0))
.

Definition algoveri_unionfind_find_return_wit_1 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root_2: Z) (current: (@list Z)) (root: Z) (i: Z) (PreH1 : ((Znth i current 0) = i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root)) (PreH14 : (root < n_pre)) (PreH15 : ((Zlength (current)) = n_pre)) (PreH16 : (Valid current rr )) (PreH17 : (Stable pp current rr )) (PreH18 : (Root current root )) (PreH19 : (root = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current) (rr) (i)) = root)) (PreH21 : ((Znth root_2 pp 0) = root_2)) (PreH22 : (root_2 < n_pre)) (PreH23 : (0 <= root_2)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root_2)) (PreH32 : (root_2 < n_pre)) (PreH33 : ((Representative (pp) (rr) (root_2)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre current )
|--
  EX (result_parent: (@list Z)) ,
  “ ((Zlength (result_parent)) = n_pre) ” 
  &&  “ (Valid result_parent rr ) ” 
  &&  “ (root = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (Stable pp result_parent rr ) ”
  &&  (IntArray.full parent_pre n_pre result_parent )
.

Definition algoveri_unionfind_find_partial_solve_wit_1 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : (root < n_pre)) (PreH2 : (0 <= root)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) (PreH10 : (0 <= root)) (PreH11 : (root < n_pre)) (PreH12 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH13 : (i_pre < n_pre)) (PreH14 : (i_pre >= 0)) (PreH15 : (1 <= n_pre)) (PreH16 : (n_pre <= INT_MAX)) (PreH17 : (n_pre = (Zlength (pp)))) (PreH18 : (n_pre = (Zlength (rr)))) (PreH19 : (0 <= i_pre)) (PreH20 : (i_pre < n_pre)) (PreH21 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre pp )
|--
  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (((parent_pre + (root * sizeof(INT)))) # Int  |-> (Znth root pp 0))
  **  (IntArray.missing_i parent_pre root 0 n_pre pp )
.

Definition algoveri_unionfind_find_partial_solve_wit_2 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (PreH1 : ((Znth root pp 0) <> root)) (PreH2 : (root < n_pre)) (PreH3 : (0 <= root)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= root)) (PreH12 : (root < n_pre)) (PreH13 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH14 : (i_pre < n_pre)) (PreH15 : (i_pre >= 0)) (PreH16 : (1 <= n_pre)) (PreH17 : (n_pre <= INT_MAX)) (PreH18 : (n_pre = (Zlength (pp)))) (PreH19 : (n_pre = (Zlength (rr)))) (PreH20 : (0 <= i_pre)) (PreH21 : (i_pre < n_pre)) (PreH22 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre pp )
|--
  “ ((Znth root pp 0) <> root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (((parent_pre + (root * sizeof(INT)))) # Int  |-> (Znth root pp 0))
  **  (IntArray.missing_i parent_pre root 0 n_pre pp )
.

Definition algoveri_unionfind_find_partial_solve_wit_3 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (n_pre = (Zlength (pp)))) (PreH6 : (n_pre = (Zlength (rr)))) (PreH7 : (0 <= i_pre)) (PreH8 : (i_pre < n_pre)) (PreH9 : (Valid pp rr )) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (0 <= root_2)) (PreH13 : (root_2 < n_pre)) (PreH14 : ((Zlength (current)) = n_pre)) (PreH15 : (Valid current rr )) (PreH16 : (Stable pp current rr )) (PreH17 : (Root current root_2 )) (PreH18 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH19 : ((Representative (current) (rr) (i)) = root_2)) (PreH20 : ((Znth root pp 0) = root)) (PreH21 : (root < n_pre)) (PreH22 : (0 <= root)) (PreH23 : (1 <= n_pre)) (PreH24 : (n_pre <= INT_MAX)) (PreH25 : (n_pre = (Zlength (pp)))) (PreH26 : (n_pre = (Zlength (rr)))) (PreH27 : (0 <= i_pre)) (PreH28 : (i_pre < n_pre)) (PreH29 : (Valid pp rr )) (PreH30 : (0 <= root)) (PreH31 : (root < n_pre)) (PreH32 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH33 : (i_pre < n_pre)) (PreH34 : (i_pre >= 0)) (PreH35 : (1 <= n_pre)) (PreH36 : (n_pre <= INT_MAX)) (PreH37 : (n_pre = (Zlength (pp)))) (PreH38 : (n_pre = (Zlength (rr)))) (PreH39 : (0 <= i_pre)) (PreH40 : (i_pre < n_pre)) (PreH41 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre current )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= root_2) ” 
  &&  “ (root_2 < n_pre) ” 
  &&  “ ((Zlength (current)) = n_pre) ” 
  &&  “ (Valid current rr ) ” 
  &&  “ (Stable pp current rr ) ” 
  &&  “ (Root current root_2 ) ” 
  &&  “ (root_2 = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Representative (current) (rr) (i)) = root_2) ” 
  &&  “ ((Znth root pp 0) = root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (((parent_pre + (i * sizeof(INT)))) # Int  |-> (Znth i current 0))
  **  (IntArray.missing_i parent_pre i 0 n_pre current )
.

Definition algoveri_unionfind_find_partial_solve_wit_4 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current)) = n_pre)) (PreH16 : (Valid current rr )) (PreH17 : (Stable pp current rr )) (PreH18 : (Root current root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre current )
|--
  “ ((Znth i current 0) <> i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= root_2) ” 
  &&  “ (root_2 < n_pre) ” 
  &&  “ ((Zlength (current)) = n_pre) ” 
  &&  “ (Valid current rr ) ” 
  &&  “ (Stable pp current rr ) ” 
  &&  “ (Root current root_2 ) ” 
  &&  “ (root_2 = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Representative (current) (rr) (i)) = root_2) ” 
  &&  “ ((Znth root pp 0) = root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (((parent_pre + (i * sizeof(INT)))) # Int  |-> (Znth i current 0))
  **  (IntArray.missing_i parent_pre i 0 n_pre current )
.

Definition algoveri_unionfind_find_partial_solve_wit_5 := 
forall (n_pre: Z) (parent_pre: Z) (i_pre: Z) (rr: (@list Z)) (pp: (@list Z)) (root: Z) (current: (@list Z)) (root_2: Z) (i: Z) (PreH1 : ((Znth i current 0) <> i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= i)) (PreH4 : (1 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (n_pre = (Zlength (pp)))) (PreH7 : (n_pre = (Zlength (rr)))) (PreH8 : (0 <= i_pre)) (PreH9 : (i_pre < n_pre)) (PreH10 : (Valid pp rr )) (PreH11 : (0 <= i)) (PreH12 : (i < n_pre)) (PreH13 : (0 <= root_2)) (PreH14 : (root_2 < n_pre)) (PreH15 : ((Zlength (current)) = n_pre)) (PreH16 : (Valid current rr )) (PreH17 : (Stable pp current rr )) (PreH18 : (Root current root_2 )) (PreH19 : (root_2 = (Representative (pp) (rr) (i_pre)))) (PreH20 : ((Representative (current) (rr) (i)) = root_2)) (PreH21 : ((Znth root pp 0) = root)) (PreH22 : (root < n_pre)) (PreH23 : (0 <= root)) (PreH24 : (1 <= n_pre)) (PreH25 : (n_pre <= INT_MAX)) (PreH26 : (n_pre = (Zlength (pp)))) (PreH27 : (n_pre = (Zlength (rr)))) (PreH28 : (0 <= i_pre)) (PreH29 : (i_pre < n_pre)) (PreH30 : (Valid pp rr )) (PreH31 : (0 <= root)) (PreH32 : (root < n_pre)) (PreH33 : ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre)))) (PreH34 : (i_pre < n_pre)) (PreH35 : (i_pre >= 0)) (PreH36 : (1 <= n_pre)) (PreH37 : (n_pre <= INT_MAX)) (PreH38 : (n_pre = (Zlength (pp)))) (PreH39 : (n_pre = (Zlength (rr)))) (PreH40 : (0 <= i_pre)) (PreH41 : (i_pre < n_pre)) (PreH42 : (Valid pp rr )) ,
  (IntArray.full parent_pre n_pre current )
|--
  “ ((Znth i current 0) <> i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= root_2) ” 
  &&  “ (root_2 < n_pre) ” 
  &&  “ ((Zlength (current)) = n_pre) ” 
  &&  “ (Valid current rr ) ” 
  &&  “ (Stable pp current rr ) ” 
  &&  “ (Root current root_2 ) ” 
  &&  “ (root_2 = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ ((Representative (current) (rr) (i)) = root_2) ” 
  &&  “ ((Znth root pp 0) = root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ (0 <= root) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ” 
  &&  “ (0 <= root) ” 
  &&  “ (root < n_pre) ” 
  &&  “ ((Representative (pp) (rr) (root)) = (Representative (pp) (rr) (i_pre))) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (i_pre >= 0) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (n_pre = (Zlength (pp))) ” 
  &&  “ (n_pre = (Zlength (rr))) ” 
  &&  “ (0 <= i_pre) ” 
  &&  “ (i_pre < n_pre) ” 
  &&  “ (Valid pp rr ) ”
  &&  (((parent_pre + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i parent_pre i 0 n_pre current )
.

Module Type VC_Correct.


Axiom proof_of_algoveri_unionfind_find_safety_wit_1 : algoveri_unionfind_find_safety_wit_1.
Axiom proof_of_algoveri_unionfind_find_safety_wit_2 : algoveri_unionfind_find_safety_wit_2.
Axiom proof_of_algoveri_unionfind_find_safety_wit_3 : algoveri_unionfind_find_safety_wit_3.
Axiom proof_of_algoveri_unionfind_find_safety_wit_4 : algoveri_unionfind_find_safety_wit_4.
Axiom proof_of_algoveri_unionfind_find_safety_wit_5 : algoveri_unionfind_find_safety_wit_5.
Axiom proof_of_algoveri_unionfind_find_safety_wit_6 : algoveri_unionfind_find_safety_wit_6.
Axiom proof_of_algoveri_unionfind_find_safety_wit_7 : algoveri_unionfind_find_safety_wit_7.
Axiom proof_of_algoveri_unionfind_find_safety_wit_8 : algoveri_unionfind_find_safety_wit_8.
Axiom proof_of_algoveri_unionfind_find_safety_wit_9 : algoveri_unionfind_find_safety_wit_9.
Axiom proof_of_algoveri_unionfind_find_entail_wit_1 : algoveri_unionfind_find_entail_wit_1.
Axiom proof_of_algoveri_unionfind_find_entail_wit_2 : algoveri_unionfind_find_entail_wit_2.
Axiom proof_of_algoveri_unionfind_find_entail_wit_3 : algoveri_unionfind_find_entail_wit_3.
Axiom proof_of_algoveri_unionfind_find_entail_wit_4 : algoveri_unionfind_find_entail_wit_4.
Axiom proof_of_algoveri_unionfind_find_return_wit_1 : algoveri_unionfind_find_return_wit_1.
Axiom proof_of_algoveri_unionfind_find_partial_solve_wit_1 : algoveri_unionfind_find_partial_solve_wit_1.
Axiom proof_of_algoveri_unionfind_find_partial_solve_wit_2 : algoveri_unionfind_find_partial_solve_wit_2.
Axiom proof_of_algoveri_unionfind_find_partial_solve_wit_3 : algoveri_unionfind_find_partial_solve_wit_3.
Axiom proof_of_algoveri_unionfind_find_partial_solve_wit_4 : algoveri_unionfind_find_partial_solve_wit_4.
Axiom proof_of_algoveri_unionfind_find_partial_solve_wit_5 : algoveri_unionfind_find_partial_solve_wit_5.

End VC_Correct.
