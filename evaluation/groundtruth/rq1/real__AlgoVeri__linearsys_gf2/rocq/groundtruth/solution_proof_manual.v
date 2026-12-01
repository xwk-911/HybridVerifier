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
From PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq.helper_lib.
Local Opaque IntArray.full IntArray.missing_i.
Local Opaque Int64Array.full Int64Array.missing_i Int64Array.undef_full Int64Array.undef_seg.
From PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq Require Import helper_lib.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_1 : algoveri_linearsys_gf2_entail_wit_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_1.
right;intros.
pose proof(gauss_initial rows_pre cols_pre mm bb(fun _=>0)PreH5)as Hinitial.
destruct PreH5 as[Hrows[Hcols[Hm[Hr[Hmb Hrb]]]]].
Exists(fun _ : Z=>0);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_2 : algoveri_linearsys_gf2_entail_wit_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_2.
right;intros;pose proof(column_zero_initial cols_pre mat col rank);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_3 : algoveri_linearsys_gf2_entail_wit_3.
Proof. unfold algoveri_linearsys_gf2_entail_wit_3.
right;intros;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_5_1 : algoveri_linearsys_gf2_entail_wit_5_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_5_1.
right;intros;assert(r=rows_pre)by lia;subst r;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_5_2 : algoveri_linearsys_gf2_entail_wit_5_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_5_2.
right;intros.
assert(Hone:Znth(r*cols_pre+col)mat 0=1)by(eapply binary_land_nonzero;[eassumption|lia|eassumption]).
entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_6 : algoveri_linearsys_gf2_entail_wit_6.
Proof. unfold algoveri_linearsys_gf2_entail_wit_6.
right;intros;pose proof(swap_progress_initial rows_pre cols_pre(ReadMatrix cols_pre mat)rank pivot);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_7 : algoveri_linearsys_gf2_entail_wit_7.
Proof. unfold algoveri_linearsys_gf2_entail_wit_7.
right;intros;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_9 : algoveri_linearsys_gf2_entail_wit_9.
Proof. unfold algoveri_linearsys_gf2_entail_wit_9.
right;intros;assert(c=cols_pre)by lia;subst c;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_11 : algoveri_linearsys_gf2_entail_wit_11.
Proof. unfold algoveri_linearsys_gf2_entail_wit_11.
right;intros;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_12 : algoveri_linearsys_gf2_entail_wit_12.
Proof. unfold algoveri_linearsys_gf2_entail_wit_12.
right;intros.
pose proof(add_progress_initial rows_pre cols_pre(ReadMatrix cols_pre elmat)r rank col).
assert(Hone:Znth(r*cols_pre+col)elmat 0=1)by(eapply binary_land_nonzero;[eassumption|lia|eassumption]).
entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_13 : algoveri_linearsys_gf2_entail_wit_13.
Proof. unfold algoveri_linearsys_gf2_entail_wit_13.
right;intros;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_15 : algoveri_linearsys_gf2_entail_wit_15.
Proof. unfold algoveri_linearsys_gf2_entail_wit_15.
right;intros;assert(c=cols_pre)by lia;subst c;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_17 : algoveri_linearsys_gf2_entail_wit_17.
Proof. unfold algoveri_linearsys_gf2_entail_wit_17.
right;intros;assert(r=rows_pre)by lia;subst r;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_20 : algoveri_linearsys_gf2_entail_wit_20.
Proof. unfold algoveri_linearsys_gf2_entail_wit_20.
right;intros;assert(Zeros 0=(@nil Z))by reflexivity;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_21 : algoveri_linearsys_gf2_entail_wit_21.
Proof. unfold algoveri_linearsys_gf2_entail_wit_21.
right;intros;pose proof(zeros_step i ltac:(lia));entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_22 : algoveri_linearsys_gf2_entail_wit_22.
Proof. unfold algoveri_linearsys_gf2_entail_wit_22.
right;intros;assert(i=cols_pre)by lia;subst i;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_23 : algoveri_linearsys_gf2_entail_wit_23.
Proof. unfold algoveri_linearsys_gf2_entail_wit_23.
right;intros;pose proof(output_state_initial rows_pre cols_pre mm bb finalmat finalrhs rank pivots ltac:(lia)PreH8);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_24 : algoveri_linearsys_gf2_entail_wit_24.
Proof. unfold algoveri_linearsys_gf2_entail_wit_24.
right;intros;pose proof(row_zero_initial cols_pre finalmat r);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_25 : algoveri_linearsys_gf2_entail_wit_25.
Proof. unfold algoveri_linearsys_gf2_entail_wit_25.
right;intros;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_27_1 : algoveri_linearsys_gf2_entail_wit_27_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_27_1.
right;intros;assert(c=cols_pre)by lia;subst c;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_27_2 : algoveri_linearsys_gf2_entail_wit_27_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_27_2.
right;intros.
assert(Hone:Znth(r*cols_pre+c)finalmat 0=1)by(eapply binary_land_nonzero;[eassumption|lia|eassumption]).
entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_return_wit_1 : algoveri_linearsys_gf2_return_wit_1.
Proof. unfold algoveri_linearsys_gf2_return_wit_1.
right;intros;assert(r=rows_pre)by lia;subst r.
pose proof(output_state_success rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots PreH6 PreH12)as Hanswer.
destruct PreH12 as[_[Hlen[Hbinary _]]];entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_return_wit_2 : algoveri_linearsys_gf2_return_wit_2.
Proof. unfold algoveri_linearsys_gf2_return_wit_2.
right;intros.
pose proof(output_state_failure rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank pivots r PreH7 PreH13
 ltac:(unfold Index;lia)PreH15 PreH1)as Hanswer.
destruct PreH13 as[_[Hlen[Hbinary _]]];entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_4 : algoveri_linearsys_gf2_entail_wit_4.
Proof. unfold algoveri_linearsys_gf2_entail_wit_4.
right;intros.
assert(Hz:ReadMatrix cols_pre mat r col_2=false)by(unfold ReadMatrix;eapply binary_land_zero;[eassumption|lia|eassumption]).
pose proof(column_zero_step cols_pre mat col_2 rank_2 r PreH16 Hz).
Exists col_2 rank_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_8 : algoveri_linearsys_gf2_entail_wit_8.
Proof. unfold algoveri_linearsys_gf2_entail_wit_8.
right;intros.
assert(Hswap:SwapProgress rows_pre cols_pre(ReadMatrix cols_pre mat)
 (ReadMatrix cols_pre(SwapCells cols_pre swapped_2 rank_2 pivot_2 c))rank_2 pivot_2(c+1))
 by(apply swap_array_step;try eassumption;unfold Index;lia).
assert(Hbin:Binary(SwapCells cols_pre swapped_2 rank_2 pivot_2 c))
 by(apply(swap_cells_binary rows_pre);try eassumption;unfold Index;lia).
assert(Hlen:Zlength(SwapCells cols_pre swapped_2 rank_2 pivot_2 c)=rows_pre*cols_pre)
 by(unfold SwapCells;rewrite !Zlength_replace_Znth;assumption).
Exists pivot_2 col_2 rank_2;unfold SwapCells in *;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_10 : algoveri_linearsys_gf2_entail_wit_10.
Proof. unfold algoveri_linearsys_gf2_entail_wit_10.
right;intros.
assert(Hnew:Eliminating rows_pre cols_pre mm bb swapped(SwapValues rr rank pivot)rank col pp 0)
 by(eapply swap_eliminating;try eassumption;lia).
assert(Hb:Binary(SwapValues rr rank pivot))by(apply swap_values_binary;[eassumption|unfold Index;lia|unfold Index;lia]).
assert(Hlen:Zlength(SwapValues rr rank pivot)=rows_pre)by(rewrite swap_values_length;assumption).
assert(Hrange:0<=Znth rank rr 0<=1)by(pose proof(binary_at rr rank PreH20 ltac:(lia));unfold BinaryValue in *;lia).
unfold SwapValues in *;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_14 : algoveri_linearsys_gf2_entail_wit_14.
Proof. unfold algoveri_linearsys_gf2_entail_wit_14.
right;intros.
assert(Hstep:AddProgress rows_pre cols_pre(ReadMatrix cols_pre elmat)
 (ReadMatrix cols_pre(replace_Znth(r_2*cols_pre+c)(Z.lxor(Znth(r_2*cols_pre+c)added_2 0)(Znth(rank_2*cols_pre+c)added_2 0))added_2))r_2 rank_2 col_2(c+1))
 by(apply xor_array_step;try eassumption;unfold Index;lia).
assert(Hbin:Binary(replace_Znth(r_2*cols_pre+c)(Z.lxor(Znth(r_2*cols_pre+c)added_2 0)(Znth(rank_2*cols_pre+c)added_2 0))added_2))
 by(apply(xor_array_binary rows_pre cols_pre);try eassumption;unfold Index;lia).
assert(Hlen:Zlength(replace_Znth(r_2*cols_pre+c)(Z.lxor(Znth(r_2*cols_pre+c)added_2 0)(Znth(rank_2*cols_pre+c)added_2 0))added_2)=rows_pre*cols_pre)
 by(rewrite Zlength_replace_Znth;assumption).
Exists rank_2 col_2 pivot_2 tmp_rhs_2 r_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_16_1 : algoveri_linearsys_gf2_entail_wit_16_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_16_1.
right;intros.
assert(Hstep:Eliminating rows_pre cols_pre mm bb added
 (replace_Znth r(Z.lxor(Znth r elrhs_2 0)(Znth rank_2 elrhs_2 0))elrhs_2)rank_2 col_2 pp(r+1))
 by(eapply eliminating_add;try eassumption;unfold Index;lia).
assert(Hbin:Binary(replace_Znth r(Z.lxor(Znth r elrhs_2 0)(Znth rank_2 elrhs_2 0))elrhs_2))
 by(apply xor_vector_binary;[eassumption|unfold Index;lia|unfold Index;lia]).
assert(Hlen:Zlength(replace_Znth r(Z.lxor(Znth r elrhs_2 0)(Znth rank_2 elrhs_2 0))elrhs_2)=rows_pre)
 by(rewrite Zlength_replace_Znth;assumption).
Exists rank_2 col_2 pivot_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_16_2 : algoveri_linearsys_gf2_entail_wit_16_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_16_2.
right;intros.
assert(Hstep:Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp(r+1))
 by(apply eliminating_keep;[eassumption|left;assumption]).
subst r;Exists rank_2 col_2 pivot_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_16_3 : algoveri_linearsys_gf2_entail_wit_16_3.
Proof. unfold algoveri_linearsys_gf2_entail_wit_16_3.
right;intros.
assert(Hz:ReadMatrix cols_pre elmat_2 r col_2=false)by(unfold ReadMatrix;eapply binary_land_zero;[eassumption|lia|eassumption]).
assert(Hstep:Eliminating rows_pre cols_pre mm bb elmat_2 elrhs_2 rank_2 col_2 pp(r+1))
 by(apply eliminating_keep;[eassumption|right;assumption]).
Exists rank_2 col_2 pivot_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_18_1 : algoveri_linearsys_gf2_entail_wit_18_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_18_1.
right;intros.
assert(Hstep:Gauss rows_pre cols_pre mm bb elmat elrhs(rank+1)(col+1)(SetPivot pp_2 rank col))
 by(apply gauss_extend;try eassumption;lia).
Exists(SetPivot pp_2 rank col);entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_18_2 : algoveri_linearsys_gf2_entail_wit_18_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_18_2.
right;intros.
pose proof(gauss_skip rows_pre cols_pre mm bb mat_2 rr_2 rank col pp_2 PreH11 ltac:(lia)PreH13)as Hstep.
Exists pp_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_19_1 : algoveri_linearsys_gf2_entail_wit_19_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_19_1.
right;intros.
assert(Hfinished:Finished rows_pre cols_pre mm bb mat rr rank pp)by(eapply gauss_finished;[eassumption|left;lia]).
Exists pp;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_19_2 : algoveri_linearsys_gf2_entail_wit_19_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_19_2.
right;intros.
assert(Hfinished:Finished rows_pre cols_pre mm bb mat rr rank pp)by(eapply gauss_finished;[eassumption|right;lia]).
Exists pp;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_26 : algoveri_linearsys_gf2_entail_wit_26.
Proof. unfold algoveri_linearsys_gf2_entail_wit_26.
right;intros.
assert(Hz:ReadMatrix cols_pre finalmat r_2 c=false)by(unfold ReadMatrix;eapply binary_land_zero;[eassumption|lia|eassumption]).
pose proof(row_zero_step cols_pre finalmat r_2 c PreH17 Hz).
Exists r_2 rank_3 rank_3;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_28_1 : algoveri_linearsys_gf2_entail_wit_28_1.
Proof. unfold algoveri_linearsys_gf2_entail_wit_28_1.
right;intros.
assert(Hstep:OutputState rows_pre cols_pre mm bb finalmat finalrhs
 (replace_Znth pivot_col(Z.land(Znth r finalrhs 0)1)ss_2)rank_2 pivots(r+1))
 by(eapply output_state_write;try eassumption;unfold Index;lia).
Exists rank_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
Lemma proof_of_algoveri_linearsys_gf2_entail_wit_28_2 : algoveri_linearsys_gf2_entail_wit_28_2.
Proof. unfold algoveri_linearsys_gf2_entail_wit_28_2.
right;intros.
assert(Hstep:OutputState rows_pre cols_pre mm bb finalmat finalrhs ss_2 rank_2 pivots(r+1))
 by(apply output_state_zero;try eassumption;unfold Index;lia).
Exists rank_2;entailer!.
all: try solve [repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Gauss _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 H) as [Hrows_gf2 [Hcols_gf2 [Hmatlen_gf2 [Hrhslen_gf2 [Hmatbin_gf2 Hrhsbin_gf2]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : Eliminating _ _ _ _ _ _ _ _ _ _ |- _ => destruct (proj1 (proj1 H)) as [Hrows_elim [Hcols_elim [Hmatlen_elim [Hrhslen_elim [Hmatbin_elim Hrhsbin_elim]]]]] end; repeat match goal with H : Zlength ?xs = ?n |- context[Zlength ?xs] => rewrite H end; first [assumption | reflexivity]].
all: try solve [match goal with H : ?value = 1 |- Z.land ?value 1 <> 0 => rewrite H; discriminate end].
Qed.
