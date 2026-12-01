From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
Lemma proof_of_twoway_strstr_return_wit_3:twoway_strstr_return_wit_3.
Proof. unfold twoway_strstr_return_wit_3;right;intros;
 assert(Hend:l=Zlength hs)by(apply string_zero_is_end;[assumption|lia|assumption]);
 assert(Hlong:l<Zlength ns)by(apply string_nonzero_before_end;[lia|assumption]);
 pose proof(no_match_if_needle_longer hs ns ltac:(lia))as Hnone;
 pose proof(no_match_result hs ns h_pre Hnone)as Hresult;two_way_entailer.
Qed.
Print Assumptions proof_of_twoway_strstr_return_wit_3.
