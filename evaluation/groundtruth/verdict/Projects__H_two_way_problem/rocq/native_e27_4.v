From PVbench.Projects.H_two_way_problem.rocq Require Import bits_model factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import skip_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import cursor_support.
Lemma proof_of_twoway_strstr_entail_wit_27_4:twoway_strstr_entail_wit_27_4.
Proof. unfold twoway_strstr_entail_wit_27_4;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 subst l;rewrite suffix_payload_at in* by lia;
 replace(off_2+(Zlength ns-1))with(off_2+Zlength ns-1)in*by lia;
 set(byte:=Znth(off_2+Zlength ns-1)hs 0)in*;
 change(8*4)with 32 in PreH35;
 rewrite(zdiv_equiv byte 32)in PreH35 by lia;
 rewrite(Z.rem_mod_nonneg byte 32)in PreH35 by lia;
 rewrite native_single_bit_exact in PreH35 by(pose proof(Z.mod_pos_bound byte 32 ltac:(lia));lia);
 pose proof(land_single_zero(Znth(byte/32)bs_2 0)(byte mod 32)ltac:(pose proof(Z.mod_pos_bound byte 32 ltac:(lia));lia)PreH35)as Hbit;
 pose proof(prepared_byte_absent ns bs_2 sh_2 byte PreH29 ltac:(lia)Hbit)as Habsent;
 pose proof(absent_byte_jump hs ns off_2 ltac:(lia)ltac:(lia)PreH25 Habsent)as Hnext;
 pose proof(eq_range_empty hs ns(off_2+Zlength ns)0)as Hrange;
 assert(Hmemory:Memory 0 mem0)by(left;reflexivity);
 subst h;subst z;Exists ending_2(off_2+Zlength ns);
 replace(h_pre+off_2+Zlength ns)with(h_pre+(off_2+Zlength ns))by lia;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs(off_2+Zlength ns)ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_27_4.
