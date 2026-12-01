From PVbench.Projects.H_two_way_problem.rocq Require Import critical_model skip_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import plan_model cursor_support factor_model.
Lemma proof_of_twoway_strstr_entail_wit_27_5:twoway_strstr_entail_wit_27_5.
Proof. unfold twoway_strstr_entail_wit_27_5;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 assert(Hk:k<Zlength ns)by(eapply string_nonzero_before_end;eauto;lia);
 rewrite payload_byte in PreH1 by lia;rewrite suffix_payload_at in PreH1 by lia;
 pose proof PreH16 as Hplan;destruct Hplan as[original_p[Hcandidate Hplanbranches]];
 destruct(candidate_bounds ns ms original_p Hcandidate)as[Hmsbounds[Hcutbounds Hpbound]];
 pose proof(matched_right_range hs ns off_2(Cut ms)mem k ltac:(lia)PreH28 PreH37)as Hmatched;
 pose proof(candidate_right_mismatch hs ns off_2 ms original_p k Hcandidate ltac:(lia)ltac:(lia)Hk PreH27 Hmatched PreH1)as Hnext;
 replace(off_2+(k-Cut ms+1))with(off_2+k-Idx ms)in Hnext by(unfold Cut;lia);
 pose proof(encoded_index_difference ms k Hmsbounds ltac:(lia)ltac:(lia))as Hwrap;
 rewrite Hwrap;
 pose proof(eq_range_empty hs ns(off_2+k-Idx ms)0)as Hrange;
 assert(Hmemory:Memory 0 mem0)by(left;reflexivity);
 subst h;subst z;Exists ending_2(off_2+k-Idx ms);
 replace(h_pre+off_2+(k-Idx ms))with(h_pre+(off_2+k-Idx ms))by lia;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs(off_2+k-Idx ms)ltac:(unfold Cut in*;lia));two_way_entailer;unfold Cut in*;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_27_5.
