Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib search_model.
Import ListNotations.
Local Open Scope Z_scope.
Definition Zeros(n:Z):list Z:=repeat 0(Z.to_nat n).
