Require Import Coq.ZArith.ZArith.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.
Definition Freeable(pointer count width:Z):Assertion:=
  if Z.eq_dec width 4 then IntArray.undef_full pointer count else Int64Array.undef_full pointer count.
