From PVbench.Projects.H_two_way_problem.rocq Require Import scan_pivot_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_11_4:twoway_strstr_entail_wit_11_4.
Proof. unfold twoway_strstr_entail_wit_11_4;right;intros;
 rewrite PreH21 in*;repeat rewrite payload_byte in* by lia;
 pose proof(scan_pivot_change ns (-1) l_2 ip_2 jp k p_2 PreH27 ltac:(lia)ltac:(lia)ltac:(lia))as Hnext;
 assert(Hidx:Idx jp=jp).
 { unfold Idx;destruct(Z.eqb_spec jp 4294967295);[lia|reflexivity]. }
 assert(Hwrap1:unsigned_last_nbits(jp+1)32=jp+1).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 assert(Hwrap2:unsigned_last_nbits(jp+1+1)32=jp+1+1).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 rewrite Hidx,Hwrap1,Hwrap2;two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_11_4.
