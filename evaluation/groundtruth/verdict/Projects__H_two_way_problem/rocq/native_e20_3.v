From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import string_heap.
Lemma proof_of_twoway_strstr_entail_wit_20_3:twoway_strstr_entail_wit_20_3.
Proof. unfold twoway_strstr_entail_wit_20_3;left;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 subst h;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(UCharArray.full_split_to_missing_i h_pre 0(Zlength hs+1)(hs++[0])0 ltac:(lia));
 change(sizeof(UCHAR))with 1;rewrite Z.mul_1_r,Z.add_0_r;
 prop_apply valid_store_uchar;Intros;unfold isvalidptr_char in*;
 entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_20_3.
