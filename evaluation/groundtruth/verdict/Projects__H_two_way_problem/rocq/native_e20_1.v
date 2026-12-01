From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_20_1:twoway_strstr_entail_wit_20_1.
Proof. unfold twoway_strstr_entail_wit_20_1;right;intros;change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;repeat rewrite Z.quot_1_r in*;subst h;subst z2;unfold unsigned_last_nbits in PreH1;change(2^32)with 4294967296 in PreH1;rewrite Z.mod_small in PreH1 by lia;Exists (Zlength hs);
 assert(Hroom:off_2+Zlength ns<=Zlength hs)by lia;
 assert(Hbyte:0<=Znth(Zlength ns-1)(sublist off_2(Zlength hs)hs++[0])0<256).
 { rewrite suffix_payload_at by lia;pose proof(nonzero_byte_at hs(off_2+(Zlength ns-1))ltac:(assumption)ltac:(lia));lia. }
 assert(Hbucket:0<=Z.quot(Znth(Zlength ns-1)(sublist off_2(Zlength hs)hs++[0])0)32<8).
 { rewrite zdiv_equiv by lia;apply byte_table_bucket;exact Hbyte. }
 two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_20_1.
