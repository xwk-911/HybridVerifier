From PVbench.Projects.H_two_way_problem.rocq Require Import cursor_support.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_18_1:twoway_strstr_entail_wit_18_1.
Proof. unfold twoway_strstr_entail_wit_18_1;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 subst h;subst z;rewrite PreH34 in*;
 eapply derivable1_trans;[|apply derivable1_orp_intros1];
 Exists sh_2 bs_2 ending_2 off_2;
 sep_apply(haystack_cursor_restore h_pre hs ending_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs off_2 ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_18_1.
