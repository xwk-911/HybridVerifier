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
From PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.helper_lib.
Local Opaque IntArray.full IntArray.missing_i.
Local Opaque IntArray.undef_full IntArray.undef_seg.
Lemma proof_of_algoveri_unionfind_find_entail_wit_1 : algoveri_unionfind_find_entail_wit_1.
Proof. unfold algoveri_unionfind_find_entail_wit_1; intros n_pre parent_pre i_pre rr pp PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
 entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_entail_wit_2 : algoveri_unionfind_find_entail_wit_2.
Proof. unfold algoveri_unionfind_find_entail_wit_2; left; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
 pose proof(proj2 PreH10 root ltac:(lia)) as [Hnext _].
 pose proof(representative_step pp rr root PreH10 ltac:(lia) PreH1) as Hrep. entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_entail_wit_3 : algoveri_unionfind_find_entail_wit_3.
Proof. unfold algoveri_unionfind_find_entail_wit_3; left; intros n_pre parent_pre i_pre rr pp root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
 assert(Hroot : Root pp root) by exact PreH1.
 pose proof PreH13 as Hsnapshot. rewrite representative_root in PreH13 by assumption.
 pose proof(stable_initial pp rr). Exists pp. entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_entail_wit_4 : algoveri_unionfind_find_entail_wit_4.
Proof. unfold algoveri_unionfind_find_entail_wit_4; left; intros n_pre parent_pre i_pre rr pp root current_2 root_2 i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42.
 pose proof(proj2 PreH16 i ltac:(lia)) as [Hnext _].
 pose proof(compress_stable current_2 rr i root_2 PreH16 ltac:(lia) ltac:(lia) PreH1 PreH18 PreH20) as [Hvalid [Hstable Hroot]].
 pose proof(stable_trans pp current_2 (replace_Znth i root_2 current_2) rr ltac:(lia) PreH17 Hstable) as Hallstable.
 pose proof(representative_step current_2 rr i PreH16 ltac:(lia) PreH1) as Hnextrep.
 pose proof(Hstable (Znth i current_2 0) Hnext) as Hnewnextrep.
 Exists (replace_Znth i root_2 current_2). rewrite Zlength_replace_Znth. entailer!. Qed.

Lemma proof_of_algoveri_unionfind_find_return_wit_1 : algoveri_unionfind_find_return_wit_1.
Proof. unfold algoveri_unionfind_find_return_wit_1; intros n_pre parent_pre i_pre rr pp root_2 current root i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42.
 Exists current. entailer!. Qed.

