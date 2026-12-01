From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import scan_model.
Lemma proof_of_twoway_strstr_entail_wit_7:twoway_strstr_entail_wit_7.
Proof. unfold twoway_strstr_entail_wit_7;right;intros;subst l;
 change(unsigned_last_nbits(-1)32)with 4294967295;
 change(Idx 4294967295)with(-1);
 change(unsigned_last_nbits(4294967295+1)32)with 0;
 change(unsigned_last_nbits(0+1)32)with 1;
 pose proof(scan_initial ns 1 ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_7.
