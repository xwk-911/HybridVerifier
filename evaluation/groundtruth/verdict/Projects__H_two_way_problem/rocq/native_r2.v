From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import result_model string_heap.
Lemma proof_of_twoway_strstr_return_wit_2:twoway_strstr_return_wit_2.
Proof. unfold twoway_strstr_return_wit_2;right;intros;change(sizeof(UCHAR))with 1 in *;repeat rewrite Z.mul_1_r in *;repeat rewrite Z.quot_1_r in *;subst h;subst z2;
 unfold unsigned_last_nbits in PreH1;change(2^32)with 4294967296 in PreH1;rewrite Z.mod_small in PreH1 by lia;
 pose proof(no_earlier_and_no_room hs ns off ltac:(assumption)ltac:(lia))as Hnone;
 pose proof(no_match_result hs ns h_pre Hnone)as Hresult;
 sep_apply(haystack_cursor_restore h_pre hs off ltac:(lia));two_way_entailer. Qed.
Print Assumptions proof_of_twoway_strstr_return_wit_2.
