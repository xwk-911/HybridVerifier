From PVbench.Projects.H_two_way_problem.rocq Require Import period_critical_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model critical_model skip_model plan_model cursor_support.
Lemma proof_of_twoway_strstr_entail_wit_27_1:twoway_strstr_entail_wit_27_1.
Proof. unfold twoway_strstr_entail_wit_27_1;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 rewrite payload_byte in PreH2 by lia;rewrite suffix_payload_at in PreH2 by lia;
 pose proof(matched_right_range hs ns off_2(Cut ms)mem l ltac:(lia)PreH29 PreH36)as Hmatched;
 rewrite PreH10 in Hmatched;
 pose proof(plan_period_jump hs ns off_2 ms p mem0(k-1)PreH17 ltac:(lia)ltac:(lia)PreH28 Hmatched PreH2)as Hnext;
 pose proof(plan_shifted_memory hs ns off_2 ms p mem0 PreH17 ltac:(lia)Hmatched)as Hremembered;
 assert(Hmemory:Memory mem0 mem0)by(right;reflexivity);
 subst h;subst z;Exists ending_2(off_2+p);
 replace(h_pre+off_2+p)with(h_pre+(off_2+p))by lia;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs(off_2+p)ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_27_1.
