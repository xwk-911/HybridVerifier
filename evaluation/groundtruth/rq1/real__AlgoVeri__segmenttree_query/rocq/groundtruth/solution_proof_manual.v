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
Lemma proof_of_imax_return_wit_1 : imax_return_wit_1.
Proof. unfold imax_return_wit_1; left; intros.
unfold Zmax. rewrite Z.max_r by lia. entailer!. Qed.

Lemma proof_of_imax_return_wit_2 : imax_return_wit_2.
Proof. unfold imax_return_wit_2; left; intros.
unfold Zmax. rewrite Z.max_l by lia. entailer!. Qed.

Lemma proof_of_new_segment_node_entail_wit_1 : new_segment_node_entail_wit_1.
Proof. unfold new_segment_node_entail_wit_1; left; intros.
rewrite(pool_open nodes_pre start cap)by lia. unfold UndefNode. entailer!. Qed.

Lemma proof_of_new_segment_node_return_wit_1 : new_segment_node_return_wit_1.
Proof. unfold new_segment_node_return_wit_1; left; intros.
unfold Fields. entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_entail_wit_1 : algoveri_segmenttree_build_from_array_entail_wit_1.
Proof. unfold algoveri_segmenttree_build_from_array_entail_wit_1; left; intros.
subst retval. unfold Fields. entailer!. Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_return_wit_1 : algoveri_segmenttree_build_from_array_return_wit_1.
Proof. unfold algoveri_segmenttree_build_from_array_return_wit_1; left; intros.

 subst retval retval_2 retval_3. unfold Zmax.
 rewrite Z.quot_div_nonneg in * by lia.
 pose proof(midpoint low_pre high_pre ltac:(lia) ltac:(lia))as[Hmid Hsplit].
 assert(Harray:ArrayTree aa low_pre high_pre(Node start low_pre high_pre (Z.max(Value tree_2)(Value tree_3))tree_2 tree_3)).
 { apply array_branch;try lia;rewrite <-Hsplit;assumption. }
 assert(Hvl:Valid tree_2)by(exact(proj1 PreH7)). assert(Hvr:Valid tree_3)by(exact(proj1 PreH4)).
 replace(start+1+2*(low_pre+(high_pre-low_pre)/2-low_pre)-1+2*(high_pre-(low_pre+(high_pre-low_pre)/2))-1)
 with(start+2*(high_pre-low_pre)-1)by ring.
 rewrite PreH6,PreH3.
 Exists(Node start low_pre high_pre (Z.max(Value tree_2)(Value tree_3))tree_2 tree_3).
 cbn[Root Low High Value Left Right].
 rewrite(heap_open nodes_pre tree_2 Hvl),(heap_open nodes_pre tree_3 Hvr).
 unfold Fields. rewrite PreH6,PreH3. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_return_wit_2 : algoveri_segmenttree_build_from_array_return_wit_2.
Proof. unfold algoveri_segmenttree_build_from_array_return_wit_2; left; intros.

 subst retval. pose proof(array_leaf aa start low_pre high_pre ltac:(lia) ltac:(lia) PreH7)as Harray.
 replace(start+2*(high_pre-low_pre)-1)with(start+1)by lia.
 Exists(Node start low_pre high_pre(Znth low_pre aa 0)Empty Empty).
 cbn[Root Low High Value Left Right HeapTree]. unfold Fields. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_build_from_array_partial_solve_wit_1 : algoveri_segmenttree_build_from_array_partial_solve_wit_1.
Proof. unfold algoveri_segmenttree_build_from_array_partial_solve_wit_1; intros.

 sep_apply(IntArray.full_split_to_missing_i a_pre low_pre n aa 0 ltac:(lia)). entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_entail_wit_1 : algoveri_segmenttree_query_entail_wit_1.
Proof. unfold algoveri_segmenttree_query_entail_wit_1; left; intros.

 subst root_pre. rewrite(heap_open nodes_pre tree PreH2). unfold Fields. Intros. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_return_wit_1 : algoveri_segmenttree_query_return_wit_1.
Proof. unfold algoveri_segmenttree_query_return_wit_1; left; intros.

 subst retval. unfold Zmax.
 assert(Hres:QueryResult tree ql_pre qr_pre (Z.max retval_2 retval_3)).
 { apply query_join;try assumption;lia. }
 assert(Hv:Valid tree)by assumption.
 subst root_pre. rewrite(heap_open nodes_pre tree Hv). unfold Fields. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_return_wit_2 : algoveri_segmenttree_query_return_wit_2.
Proof. unfold algoveri_segmenttree_query_return_wit_2; left; intros.

 subst retval. unfold Zmax.
 assert(Hres:QueryResult tree ql_pre qr_pre (Z.max retval_2 retval_3)).
 { apply query_join;try assumption;lia. }
 assert(Hv:Valid tree)by assumption.
 subst root_pre. rewrite(heap_open nodes_pre tree Hv). unfold Fields. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_return_wit_3 : algoveri_segmenttree_query_return_wit_3.
Proof. unfold algoveri_segmenttree_query_return_wit_3; left; intros.

 pose proof(query_whole tree ql_pre qr_pre PreH9 ltac:(lia) ltac:(lia))as Hres.
 subst root_pre. rewrite(heap_open nodes_pre tree PreH9). unfold Fields. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_return_wit_4 : algoveri_segmenttree_query_return_wit_4.
Proof. unfold algoveri_segmenttree_query_return_wit_4; left; intros.

 assert(Hv:Valid tree)by assumption.
 pose proof(query_disjoint tree ql_pre qr_pre Hv ltac:(lia))as Hres.
 subst root_pre. rewrite(heap_open nodes_pre tree Hv). unfold Fields. entailer!.
 Qed.

Lemma proof_of_algoveri_segmenttree_query_return_wit_5 : algoveri_segmenttree_query_return_wit_5.
Proof. unfold algoveri_segmenttree_query_return_wit_5; left; intros.

 assert(Hv:Valid tree)by assumption.
 pose proof(query_disjoint tree ql_pre qr_pre Hv ltac:(lia))as Hres.
 subst root_pre. rewrite(heap_open nodes_pre tree Hv). unfold Fields. entailer!.
 Qed.
