Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Strings.String Coq.Strings.Ascii Coq.Lists.List.
Require Import Coq.Classes.RelationClasses Coq.Classes.Morphisms Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq Require Import spec_lib helper_lib.
From PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.missing_i IntArray.undef_full IntArray.undef_seg.



Lemma proof_of_algoveri_bipartite_check_entail_wit_1 : algoveri_bipartite_check_entail_wit_1.
Proof. unfold algoveri_bipartite_check_entail_wit_1; left; intros.
change(Zeros 0)with(@nil Z). rewrite IntArray.full_empty. sep_apply(IntArray.undef_full_to_undef_seg adj_pre(n_pre*n_pre)). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_2 : algoveri_bipartite_check_entail_wit_2.
Proof. unfold algoveri_bipartite_check_entail_wit_2; left; intros.
rewrite(zeros_step i ltac:(lia)). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_3 : algoveri_bipartite_check_entail_wit_3.
Proof. unfold algoveri_bipartite_check_entail_wit_3; left; intros.
assert(Hi:i=n_pre*n_pre)by lia. subst i. rewrite IntArray.undef_seg_empty. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_4 : algoveri_bipartite_check_entail_wit_4.
Proof. unfold algoveri_bipartite_check_entail_wit_4; left; intros.
change(Unseen 0)with(@nil Z). rewrite IntArray.full_empty. sep_apply(IntArray.undef_full_to_undef_seg color_pre n_pre). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_5 : algoveri_bipartite_check_entail_wit_5.
Proof. unfold algoveri_bipartite_check_entail_wit_5; left; intros.
rewrite(unseen_step i ltac:(lia)). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_6 : algoveri_bipartite_check_entail_wit_6.
Proof. unfold algoveri_bipartite_check_entail_wit_6; left; intros.
assert(Hi:i=n_pre)by lia. subst i. rewrite IntArray.undef_seg_empty. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_7 : algoveri_bipartite_check_entail_wit_7.
Proof. unfold algoveri_bipartite_check_entail_wit_7; left; intros.
pose proof(matrix_built_initial n_pre us vs ltac:(lia))as Hm. Exists(Zeros(n_pre*n_pre)). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_8 : algoveri_bipartite_check_entail_wit_8.
Proof. unfold algoveri_bipartite_check_entail_wit_8; left; intros.
pose proof(input_edge_bounds n_pre us vs i ltac:(assumption)ltac:(lia))as[Hu Hv].
 pose proof(matrix_index n_pre(Znth i us 0)(Znth i vs 0)Hu Hv)as Hidx.
 pose proof(matrix_index n_pre(Znth i vs 0)(Znth i us 0)Hv Hu)as Hidx'. unfold Vertex in Hu,Hv. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_9 : algoveri_bipartite_check_entail_wit_9.
Proof. unfold algoveri_bipartite_check_entail_wit_9; intros.
subst;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_10 : algoveri_bipartite_check_entail_wit_10.
Proof. unfold algoveri_bipartite_check_entail_wit_10; left; intros.
pose proof(matrix_built_step n_pre us vs i matrix_2 ltac:(assumption)ltac:(lia)ltac:(assumption))as Hm.
 Exists(replace_Znth(Znth i vs 0*n_pre+Znth i us 0)1(replace_Znth(Znth i us 0*n_pre+Znth i vs 0)1 matrix_2)). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_11 : algoveri_bipartite_check_entail_wit_11.
Proof. unfold algoveri_bipartite_check_entail_wit_11; left; intros.
assert(Hi:i=m_pre)by lia. subst i. Exists matrix_2. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_12 : algoveri_bipartite_check_entail_wit_12.
Proof. unfold algoveri_bipartite_check_entail_wit_12; left; intros.
pose proof(matrix_complete n_pre us vs m_pre matrix ltac:(assumption)ltac:(lia)PreH8)as Hm.
 pose proof(outer_initial n_pre(UGraph us vs)ltac:(lia))as Ho.
 assert(Hout:OuterState n_pre us vs 0 1(Unseen n_pre)matrix)by(split;assumption).
 Exists(Unseen n_pre). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_13 : algoveri_bipartite_check_entail_wit_13.
Proof. unfold algoveri_bipartite_check_entail_wit_13; intros.
Exists colors. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_14 : algoveri_bipartite_check_entail_wit_14.
Proof. unfold algoveri_bipartite_check_entail_wit_14; left; intros.
unfold EmptyInts. rewrite IntArray.full_empty. sep_apply(IntArray.undef_full_to_undef_seg q_pre n_pre). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_15 : algoveri_bipartite_check_entail_wit_15.
Proof. unfold algoveri_bipartite_check_entail_wit_15; left; intros.
pose proof(loop_initial n_pre us vs s base_ok base_colors matrix(proj1 PreH12)(proj2 PreH12)ltac:(unfold Vertex;lia)PreH13)as Hl.
 Exists(cons s nil)(Paint base_colors s 0). unfold EmptyInts,Paint;cbn[app]. subst;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_16 : algoveri_bipartite_check_entail_wit_16.
Proof. unfold algoveri_bipartite_check_entail_wit_16; left; intros.
prop_apply(IntArray.full_Zlength q_pre t queue). Intros.
 pose proof(row_pop n_pre us vs s base_ok base_colors h ok queue colors matrix PreH20 ltac:(lia))as Hr.
 pose proof(row_values n_pre us vs s base_ok base_colors(h+1)(Znth h queue 0)0 ok queue colors matrix Hr)as[Hv Hrest].
 Exists queue colors. unfold Vertex in Hv. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_17 : algoveri_bipartite_check_entail_wit_17.
Proof. unfold algoveri_bipartite_check_entail_wit_17; intros.
Exists row_queue row_colors. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_18 : algoveri_bipartite_check_entail_wit_18.
Proof. unfold algoveri_bipartite_check_entail_wit_18; left; intros.
pose proof(matrix_index n_pre x y ltac:(unfold Vertex;lia)ltac:(unfold Vertex;lia))as Hidx. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_19 : algoveri_bipartite_check_entail_wit_19.
Proof. unfold algoveri_bipartite_check_entail_wit_19; left; intros.
prop_apply(IntArray.full_Zlength q_pre t queue). Intros.
 pose proof(row_values n_pre us vs s base_ok base_colors h x y ok queue colors matrix PreH27)as[Hv[Hx Hothers]].
 pose proof(row_queue_room n_pre us vs s base_ok base_colors h x y ok queue colors matrix y ltac:(lia)PreH27 ltac:(unfold Vertex;lia)PreH1)as Hroom.
 assert(Hne:x<>y)by(intros He;subst x;lia). entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_20_1 : algoveri_bipartite_check_entail_wit_20_1.
Proof. unfold algoveri_bipartite_check_entail_wit_20_1; left; intros.
pose proof PreH26 as[Hm _].
 pose proof(matrix_nonzero_present n_pre(UGraph us vs)matrix x_2 y Hm ltac:(unfold Vertex;lia)ltac:(unfold Vertex;lia)PreH34)as He.
 pose proof(row_discover n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix PreH26 ltac:(unfold Vertex;lia)PreH33 He)as Hr.
 Exists(app queue_2(cons y nil))(Opposite colors_2 x_2 y)x_2 n_pre h_2 s_2. unfold Opposite,Paint in *;entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_20_2 : algoveri_bipartite_check_entail_wit_20_2.
Proof. unfold algoveri_bipartite_check_entail_wit_20_2; left; intros.
pose proof PreH28 as[Hm _].
 pose proof(matrix_nonzero_present n_pre(UGraph us vs)matrix x_2 y Hm ltac:(unfold Vertex;lia)ltac:(unfold Vertex;lia)PreH31)as He.
 pose proof(row_conflict n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix PreH28 ltac:(unfold Vertex;lia)ltac:(unfold Assigned;lia)He ltac:(lia))as Hr.
 Exists queue_2 colors_2 x_2 n_pre h_2 s_2. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_20_3 : algoveri_bipartite_check_entail_wit_20_3.
Proof. unfold algoveri_bipartite_check_entail_wit_20_3; left; intros.
pose proof(row_different n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix PreH28 ltac:(unfold Assigned;lia)ltac:(lia))as Hr.
 Exists queue_2 colors_2 x_2 n_pre h_2 s_2. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_20_4 : algoveri_bipartite_check_entail_wit_20_4.
Proof. unfold algoveri_bipartite_check_entail_wit_20_4; left; intros.
pose proof PreH26 as[Hm _].
 pose proof(matrix_zero_absent n_pre(UGraph us vs)matrix x_2 y Hm ltac:(unfold Vertex;lia)ltac:(unfold Vertex;lia)PreH29)as He.
 pose proof(row_skip n_pre us vs s_2 base_ok base_colors h_2 x_2 y ok queue_2 colors_2 matrix PreH26 He)as Hr.
 Exists queue_2 colors_2 x_2 n_pre h_2 s_2. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_21 : algoveri_bipartite_check_entail_wit_21.
Proof. unfold algoveri_bipartite_check_entail_wit_21; left; intros.
assert(Hy:y=n_pre)by lia. subst y.
 pose proof(row_finish n_pre us vs s_2 base_ok base_colors h_2 x_2 ok queue_2 colors_2 matrix PreH27)as Hl.
 Exists queue_2 colors_2 s_2 0 0. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_22 : algoveri_bipartite_check_entail_wit_22.
Proof. unfold algoveri_bipartite_check_entail_wit_22; left; intros.
prop_apply(IntArray.full_Zlength q_pre t queue). Intros.
 pose proof(loop_finish n_pre us vs s base_ok base_colors h ok queue colors matrix PreH20 ltac:(lia))as Ho.
 sep_apply(forget_queue q_pre t n_pre queue ltac:(lia)). Exists colors. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_23_1 : algoveri_bipartite_check_entail_wit_23_1.
Proof. unfold algoveri_bipartite_check_entail_wit_23_1; left; intros.
assert(Hbuilt:MatrixBuilt n_pre us vs m_pre matrix).
 { unfold MatrixBuilt,UPrefix;rewrite edge_prefix_complete by(assert(Hinputs:Inputs n_pre us vs)by assumption;destruct Hinputs as[Hlen Hrest];lia). exact(proj1 PreH19). }
 Exists done_colors. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_entail_wit_23_2 : algoveri_bipartite_check_entail_wit_23_2.
Proof. unfold algoveri_bipartite_check_entail_wit_23_2; left; intros.
pose proof(outer_skip n_pre(UGraph us vs)s base_ok base_colors(proj2 PreH13)ltac:(unfold Assigned;lia))as Ho.
 assert(Hout:OuterState n_pre us vs(s+1)base_ok base_colors matrix)by(split;[exact(proj1 PreH13)|assumption]).
 assert(Hbuilt:MatrixBuilt n_pre us vs m_pre matrix).
 { unfold MatrixBuilt,UPrefix;rewrite edge_prefix_complete by(assert(Hinputs:Inputs n_pre us vs)by assumption;destruct Hinputs as[Hlen Hrest];lia). exact(proj1 PreH13). }
 Exists base_colors. entailer!. Qed.
Lemma proof_of_algoveri_bipartite_check_return_wit_1 : algoveri_bipartite_check_return_wit_1.
Proof. unfold algoveri_bipartite_check_return_wit_1; left; intros.
assert(Hs:s=n_pre)by lia. subst s.
 pose proof(outer_answer n_pre us vs colors_2 matrix_2 ok ltac:(lia)ltac:(assumption)PreH13)as Ha.
 Exists matrix_2 colors_2. entailer!. Qed.
