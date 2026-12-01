Require Import Coq.ZArith.ZArith Coq.Lists.List.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.llrbt_insert.rocq Require Export spec_lib balance_audit.
Import ListNotations.
Local Open Scope Z_scope.
Definition Count(t:Tree):Z:=Z.of_nat(Size t).
Definition Final(keys:list Z)(x:Z):Tree:=Blacken(Insert(Build keys)x(Count(Build keys))).
Definition Written(old:list Z)(start:Z)(values:list Z):list Z:=
 sublist 0 start old++values++sublist(start+Zlength values)(Zlength old)old.
