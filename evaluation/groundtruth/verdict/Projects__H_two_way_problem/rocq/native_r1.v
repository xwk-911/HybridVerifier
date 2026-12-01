From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import result_model string_heap.
Lemma proof_of_twoway_strstr_return_wit_1:twoway_strstr_return_wit_1.
Proof. unfold twoway_strstr_return_wit_1;right;intros;change(sizeof(UCHAR))with 1 in *;repeat rewrite Z.mul_1_r in *;subst h;
 assert(Hcomplete:EqRange hs ns off 0(Zlength ns)).
 { replace(Zlength ns)with l by lia;eapply comparison_ranges_complete with(cut:=Cut ms)(memory:=mem)(k:=k);assumption. }
 assert(Hmatch:substring_at hs ns off).
 { apply complete_range_is_substring;[lia|lia|exact Hcomplete]. }
 pose proof(no_earlier_identifies_first hs ns off ltac:(assumption)Hmatch)as Hfirst;
 pose proof(matching_result_from_first hs ns h_pre off Hfirst)as Hresult;
 sep_apply(haystack_cursor_restore h_pre hs off ltac:(lia));two_way_entailer. Qed.
Print Assumptions proof_of_twoway_strstr_return_wit_1.
