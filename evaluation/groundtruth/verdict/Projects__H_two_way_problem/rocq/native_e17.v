From PVbench.Projects.H_two_way_problem.rocq Require Import cursor_support.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_17:twoway_strstr_entail_wit_17.
Proof. unfold twoway_strstr_entail_wit_17;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 subst h;subst z;
 pose proof(nonzero_suffix hs ending_2 PreH2 ltac:(lia))as Hnonzero;
 assert(Hlength:Zlength(sublist ending_2(Zlength hs)hs)=Zlength hs-ending_2)by(rewrite Zlength_sublist by lia;reflexivity);
 Exists ending_2 off_2;rewrite Hlength;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs ending_2 ltac:(lia));
 two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_17.
