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
Lemma proof_of_twoway_strstr_entail_wit_27_3:twoway_strstr_entail_wit_27_3.
Proof. unfold twoway_strstr_entail_wit_27_3;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 subst l;rewrite suffix_payload_at in* by lia;
 replace(off_2+(Zlength ns-1))with(off_2+Zlength ns-1)in*by lia;
 set(byte:=Znth(off_2+Zlength ns-1)hs 0)in*;
 pose proof(prepared_shift_value ns bs_2 sh_2 byte PreH30 ltac:(lia))as Hshift;
 rewrite Hshift in*;
 destruct(last_shift_facts ns byte)as[Hbounds[Hnone Hlast]];
 assert(Hwrap:unsigned_last_nbits(Zlength ns-LastShift ns byte)32=Zlength ns-LastShift ns byte).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 rewrite Hwrap in*;
 pose proof(last_byte_jump hs ns off_2 ltac:(lia)ltac:(lia)PreH26)as Hnext;
 pose proof(eq_range_empty hs ns(off_2+Zlength ns-LastShift ns byte)0)as Hrange;
 assert(Hmemory:Memory 0 mem0)by(left;reflexivity);
 subst h;subst z;Exists ending_2(off_2+Zlength ns-LastShift ns byte);
 replace(h_pre+off_2+(Zlength ns-LastShift ns byte))with(h_pre+(off_2+Zlength ns-LastShift ns byte))by lia;
 sep_apply(haystack_cursor_restore h_pre hs off_2 ltac:(lia));
 sep_apply(haystack_cursor_select h_pre hs(off_2+Zlength ns-LastShift ns byte)ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_27_3.
