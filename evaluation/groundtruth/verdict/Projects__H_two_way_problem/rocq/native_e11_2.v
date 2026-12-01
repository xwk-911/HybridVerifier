From PVbench.Projects.H_two_way_problem.rocq Require Import scan_extend_model factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import critical_model.
Lemma proof_of_twoway_strstr_entail_wit_11_2:twoway_strstr_entail_wit_11_2.
Proof. unfold twoway_strstr_entail_wit_11_2;right;intros;
rewrite PreH21 in*;repeat rewrite payload_byte in* by lia;
pose proof(scan_equal_extend ns (-1) l_2 ip_2 jp k p_2 PreH27 PreH3 ltac:(lia)PreH2)as Hnext;
 pose proof(encoded_index_sum ip_2(k+1)ltac:(lia)ltac:(lia))as Hsum;
 assert(Hwrap:unsigned_last_nbits(jp+(k+1))32=jp+(k+1)).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 rewrite Hsum,Hwrap;two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_11_2.
