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
From PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.groundtruth Require Import solution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib.
Local Open Scope sac.

Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.helper_lib.


Local Opaque Pool HeapTree.
Local Opaque IntArray.full IntArray.missing_i.
Lemma proof_of_new_segment_node_safety_wit_1 : new_segment_node_safety_wit_1.
Proof. unfold new_segment_node_safety_wit_1; intros.
entailer!. Qed.

Lemma proof_of_new_segment_node_safety_wit_2 : new_segment_node_safety_wit_2.
Proof. unfold new_segment_node_safety_wit_2; intros.
entailer!. Qed.

Lemma proof_of_new_segment_node_safety_wit_3 : new_segment_node_safety_wit_3.
Proof. unfold new_segment_node_safety_wit_3; intros.
entailer!. Qed.

Lemma proof_of_new_segment_node_safety_wit_4 : new_segment_node_safety_wit_4.
Proof. unfold new_segment_node_safety_wit_4; intros.
entailer!. Qed.

Lemma proof_of_new_segment_node_safety_wit_5 : new_segment_node_safety_wit_5.
Proof. unfold new_segment_node_safety_wit_5; intros.
entailer!. Qed.

Lemma proof_of_new_segment_node_safety_wit_6 : new_segment_node_safety_wit_6.
Proof. unfold new_segment_node_safety_wit_6; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_1 : algoveri_segmenttree_build_from_array_safety_wit_1.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_1; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_2 : algoveri_segmenttree_build_from_array_safety_wit_2.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_2; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_3 : algoveri_segmenttree_build_from_array_safety_wit_3.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_3; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_4 : algoveri_segmenttree_build_from_array_safety_wit_4.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_4; left; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_5 : algoveri_segmenttree_build_from_array_safety_wit_5.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_5; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_6 : algoveri_segmenttree_build_from_array_safety_wit_6.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_6; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_safety_wit_7 : algoveri_segmenttree_build_from_array_safety_wit_7.
Proof. unfold algoveri_segmenttree_build_from_array_safety_wit_7; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_2_pure; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_2 : algoveri_segmenttree_build_from_array_partial_solve_wit_2.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_2; intros _; unfold algoveri_segmenttree_build_from_array_partial_solve_wit_2_aux; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_3_pure; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_3 : algoveri_segmenttree_build_from_array_partial_solve_wit_3.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_3; intros _; unfold algoveri_segmenttree_build_from_array_partial_solve_wit_3_aux; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_4_pure; left; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
 assert(Hnl:Nonneg aa low_pre (low_pre+(high_pre-low_pre)/2))by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
 assert(Hnr:Nonneg aa (low_pre+(high_pre-low_pre)/2) high_pre)by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_4 : algoveri_segmenttree_build_from_array_partial_solve_wit_4.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_4; intros _; unfold algoveri_segmenttree_build_from_array_partial_solve_wit_4_aux; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
 assert(Hnl:Nonneg aa low_pre (low_pre+(high_pre-low_pre)/2))by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
 assert(Hnr:Nonneg aa (low_pre+(high_pre-low_pre)/2) high_pre)by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure : algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_5_pure; left; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
 assert(Hnl:Nonneg aa low_pre (low_pre+(high_pre-low_pre)/2))by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
 assert(Hnr:Nonneg aa (low_pre+(high_pre-low_pre)/2) high_pre)by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_5 : algoveri_segmenttree_build_from_array_partial_solve_wit_5.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_5; intros _; unfold algoveri_segmenttree_build_from_array_partial_solve_wit_5_aux; intros.
try rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
 assert(Hnl:Nonneg aa low_pre (low_pre+(high_pre-low_pre)/2))by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
 assert(Hnr:Nonneg aa (low_pre+(high_pre-low_pre)/2) high_pre)by(eapply (nonneg_sub aa low_pre high_pre);[eassumption|lia|lia]).
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_6 : algoveri_segmenttree_build_from_array_partial_solve_wit_6.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_6; intros.
subst retval retval_2. rewrite PreH5,PreH2.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_7 : algoveri_segmenttree_build_from_array_partial_solve_wit_7.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_7; intros.
subst retval retval_2. rewrite PreH5,PreH2.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_8 : algoveri_segmenttree_build_from_array_partial_solve_wit_8.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_8; intros.
subst retval retval_2. rewrite PreH5,PreH2.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_1 : algoveri_segmenttree_query_safety_wit_1.
Proof. unfold algoveri_segmenttree_query_safety_wit_1; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_2 : algoveri_segmenttree_query_safety_wit_2.
Proof. unfold algoveri_segmenttree_query_safety_wit_2; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_3 : algoveri_segmenttree_query_safety_wit_3.
Proof. unfold algoveri_segmenttree_query_safety_wit_3; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_4 : algoveri_segmenttree_query_safety_wit_4.
Proof. unfold algoveri_segmenttree_query_safety_wit_4; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_5 : algoveri_segmenttree_query_safety_wit_5.
Proof. unfold algoveri_segmenttree_query_safety_wit_5; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_6 : algoveri_segmenttree_query_safety_wit_6.
Proof. unfold algoveri_segmenttree_query_safety_wit_6; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_7 : algoveri_segmenttree_query_safety_wit_7.
Proof. unfold algoveri_segmenttree_query_safety_wit_7; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_safety_wit_8 : algoveri_segmenttree_query_safety_wit_8.
Proof. unfold algoveri_segmenttree_query_safety_wit_8; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_1_pure : algoveri_segmenttree_query_partial_solve_wit_1_pure.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_1_pure; left; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_1 : algoveri_segmenttree_query_partial_solve_wit_1.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_1; intros _; unfold algoveri_segmenttree_query_partial_solve_wit_1_aux; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_2_pure : algoveri_segmenttree_query_partial_solve_wit_2_pure.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_2_pure; left; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_2 : algoveri_segmenttree_query_partial_solve_wit_2.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_2; intros _; unfold algoveri_segmenttree_query_partial_solve_wit_2_aux; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_3_pure : algoveri_segmenttree_query_partial_solve_wit_3_pure.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_3_pure; left; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_3 : algoveri_segmenttree_query_partial_solve_wit_3.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_3; intros _; unfold algoveri_segmenttree_query_partial_solve_wit_3_aux; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_4_pure : algoveri_segmenttree_query_partial_solve_wit_4_pure.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_4_pure; left; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_4 : algoveri_segmenttree_query_partial_solve_wit_4.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_4; intros _; unfold algoveri_segmenttree_query_partial_solve_wit_4_aux; intros.
 pose proof(partial_children tree ql_pre qr_pre ltac:(eassumption) ltac:(lia) ltac:(lia) ltac:(lia))as[Hvl[Hvr Hview]].
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_5 : algoveri_segmenttree_query_partial_solve_wit_5.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_5; intros.
entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_query_partial_solve_wit_6 : algoveri_segmenttree_query_partial_solve_wit_6.
Proof. unfold algoveri_segmenttree_query_partial_solve_wit_6; intros.
entailer!. Qed.
