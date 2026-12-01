From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_22:twoway_strstr_entail_wit_22.
Proof. unfold twoway_strstr_entail_wit_22;right;intros;Exists ending_2;
 assert(Hk:k<Zlength ns)by(eapply string_nonzero_before_end;eauto;lia).
 rewrite payload_byte in PreH1 by lia;rewrite suffix_payload_at in PreH1 by lia;
 pose proof(eq_range_extend_right hs ns off_2(Max2(Cut ms)mem)k PreH37 PreH1)as Heq;
 assert(Hwrap:unsigned_last_nbits(k+1)32=k+1).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 rewrite Hwrap;two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_22.
