Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
From AUXLib Require Import int_auto ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import vc_support vc_rotations write_lemmas.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq.groundtruth Require Import solution_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.


Import ListNotations.
Local Opaque IntArray.full IntArray.missing_i.
Ltac list_lengths:=repeat first[rewrite Zlength_app|rewrite Zlength_cons|rewrite Zlength_nil|rewrite preorder_zlength].

Lemma proof_of_preorder_rb_pairs_entail_wit_1:preorder_rb_pairs_entail_wit_1.
Proof. unfold preorder_rb_pairs_entail_wit_1;left;intros;subst root_pre;destruct tree as[|i k c l r];cbn[Root]in *;try lia.
 assert(Hcount:1<=Count(Node i k c l r))by(apply count_positive;discriminate).
 cbn[HeapTree Key Color Left Right];unfold NodeFields;Intros;entailer!;try discriminate;try lia.
Qed.

Lemma proof_of_preorder_rb_pairs_entail_wit_2:preorder_rb_pairs_entail_wit_2.
Proof. unfold preorder_rb_pairs_entail_wit_2;right;intros.
 pose proof(count_positive tree ltac:(assumption));rewrite(written_single old start(Key tree))by lia;entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_entail_wit_3:preorder_rb_pairs_entail_wit_3.
Proof. unfold preorder_rb_pairs_entail_wit_3;right;intros.
 pose proof(count_node tree ltac:(assumption));pose proof(count_nonnegative(Right tree)).
 assert(Hwrite:replace_Znth(start+1)(Color tree)(Written old start[Key tree])=Written old start[Key tree;Color tree]).
 { change(replace_Znth(start+Zlength[Key tree])(Color tree)(Written old start[Key tree])=Written old start([Key tree]++[Color tree])).
   apply written_snoc;list_lengths;lia. }
 rewrite Hwrite;entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_entail_wit_4:preorder_rb_pairs_entail_wit_4.
Proof. unfold preorder_rb_pairs_entail_wit_4;right;intros.
 pose proof(count_node tree ltac:(assumption)).
 replace(start+2)with(start+Zlength[Key tree;Color tree])by reflexivity.
 rewrite written_concat by(rewrite ?preorder_zlength;list_lengths;lia).
 list_lengths;entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_return_wit_1:preorder_rb_pairs_return_wit_1.
Proof. unfold preorder_rb_pairs_return_wit_1;left;intros;destruct tree as[|i k c l r].
 - change(Count Empty)with 0;change(Preorder Empty)with(@nil Z).
   rewrite written_nil by assumption;replace(start+2*0)with start by lia;entailer!.
 - cbn[Root HeapTree]in *;Intros;exfalso;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_return_wit_2:preorder_rb_pairs_return_wit_2.
Proof. unfold preorder_rb_pairs_return_wit_2;right;intros.
 assert(Hcnt:Count tree=1+Count(Left tree)+Count(Right tree))by(apply count_node;assumption).
 assert(Hwrite:Written(Written old start([Key tree;Color tree]++Preorder(Left tree)))
  (start+2+2*Count(Left tree))(Preorder(Right tree))=Written old start(Preorder tree)).
 { replace(start+2+2*Count(Left tree))with(start+Zlength([Key tree;Color tree]++Preorder(Left tree)))by(rewrite Zlength_app,preorder_zlength;list_lengths;lia).
   rewrite written_concat by(list_lengths;lia).
   destruct tree;[contradiction|reflexivity]. }
 rewrite Hwrite;subst root_pre;rewrite(heap_open nodes_pre tree ltac:(assumption));unfold NodeFields;Intros;entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_1:preorder_rb_pairs_partial_solve_wit_1.
Proof. unfold preorder_rb_pairs_partial_solve_wit_1;intros.
 sep_apply(IntArray.full_split_to_missing_i out_pre start limit old 0 ltac:(lia)).
 sep_apply(store_int_undef_store_int(out_pre+start*sizeof(INT))(Znth start old 0));entailer!.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_2:preorder_rb_pairs_partial_solve_wit_2.
Proof. unfold preorder_rb_pairs_partial_solve_wit_2;intros.
 sep_apply(IntArray.full_split_to_missing_i out_pre (start+1) limit (Written old start[Key tree]) 0 ltac:(lia)).
 sep_apply(store_int_undef_store_int(out_pre+(start+1)*sizeof(INT))(Znth(start+1)(Written old start[Key tree])0));entailer!.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_3_pure:preorder_rb_pairs_partial_solve_wit_3_pure.
Proof. unfold preorder_rb_pairs_partial_solve_wit_3_pure;left;intros.
 pose proof(count_nonnegative(Left tree)).
 rewrite written_length by(rewrite ?Zlength_app,?preorder_zlength;list_lengths;lia).
 entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_3:preorder_rb_pairs_partial_solve_wit_3.
Proof. unfold preorder_rb_pairs_partial_solve_wit_3,preorder_rb_pairs_partial_solve_wit_3_aux;intros.
 pose proof(count_nonnegative(Left tree)).
 rewrite written_length by(rewrite ?Zlength_app,?preorder_zlength;list_lengths;lia).
 entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_4_pure:preorder_rb_pairs_partial_solve_wit_4_pure.
Proof. unfold preorder_rb_pairs_partial_solve_wit_4_pure;left;intros.
 pose proof(count_nonnegative(Right tree));pose proof(count_nonnegative(Left tree)).
 rewrite written_length by(rewrite ?Zlength_app,?preorder_zlength;list_lengths;lia).
 entailer!;lia.
Qed.

Lemma proof_of_preorder_rb_pairs_partial_solve_wit_4:preorder_rb_pairs_partial_solve_wit_4.
Proof. unfold preorder_rb_pairs_partial_solve_wit_4,preorder_rb_pairs_partial_solve_wit_4_aux;intros.
 pose proof(count_nonnegative(Right tree));pose proof(count_nonnegative(Left tree)).
 rewrite written_length by(rewrite ?Zlength_app,?preorder_zlength;list_lengths;lia).
 entailer!;lia.
Qed.

Print Assumptions proof_of_preorder_rb_pairs_entail_wit_1.
Print Assumptions proof_of_preorder_rb_pairs_entail_wit_2.
Print Assumptions proof_of_preorder_rb_pairs_entail_wit_3.
Print Assumptions proof_of_preorder_rb_pairs_entail_wit_4.
Print Assumptions proof_of_preorder_rb_pairs_return_wit_1.
Print Assumptions proof_of_preorder_rb_pairs_return_wit_2.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_1.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_2.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_3_pure.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_3.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_4_pure.
Print Assumptions proof_of_preorder_rb_pairs_partial_solve_wit_4.
