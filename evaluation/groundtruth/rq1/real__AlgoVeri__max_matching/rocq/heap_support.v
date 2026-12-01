Require Import Coq.ZArith.ZArith Coq.micromega.Lia.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma initialized_prefix_to_undef ptr used total values:0<=used<=total->
  IntArray.full ptr used values ** IntArray.undef_seg ptr used total |-- IntArray.undef_full ptr total.
Proof.
  intro Hbound.
  sep_apply(IntArray.full_to_undef_full ptr used values).
  sep_apply(IntArray.undef_full_to_undef_seg ptr used).
  sep_apply(IntArray.undef_seg_merge_to_undef_full ptr 0 used total Hbound).
  rewrite Z.mul_0_l,Z.add_0_r,Z.sub_0_r;entailer!.
Qed.

Print Assumptions initialized_prefix_to_undef.

Lemma initialized_prefix_shrink ptr used total values cut:0<=cut<=used->used<=total->
  IntArray.full ptr used values ** IntArray.undef_seg ptr used total |--
  IntArray.full ptr cut(sublist 0 cut values) ** IntArray.undef_seg ptr cut total.
Proof.
  intros Hcut Htotal.
  sep_apply(IntArray.full_split_to_seg ptr cut used values Hcut).
  sep_apply(IntArray.seg_to_undef_seg ptr cut used(sublist cut used values)).
  sep_apply(IntArray.undef_seg_merge_to_undef_seg ptr cut used total ltac:(lia)).
  sep_apply(IntArray.seg_to_full ptr 0 cut(sublist 0 cut values)).
  rewrite Z.mul_0_l,Z.add_0_r,Z.sub_0_r;entailer!.
Qed.
Print Assumptions initialized_prefix_shrink.
