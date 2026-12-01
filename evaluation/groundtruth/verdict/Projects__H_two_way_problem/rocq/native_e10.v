From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_10:twoway_strstr_entail_wit_10.
Proof. unfold twoway_strstr_entail_wit_10;right;intros;subst l;
 change(unsigned_last_nbits(-1)32)with 4294967295;
 change(Idx 4294967295)with(-1);
 change(unsigned_last_nbits(4294967295+1)32)with 0;
 pose proof(scan_initial ns (-1) ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_10.
