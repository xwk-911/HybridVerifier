From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import scan_model.
Lemma proof_of_twoway_strstr_entail_wit_6:twoway_strstr_entail_wit_6.
Proof. unfold twoway_strstr_entail_wit_6;left;intros;Exists bs_2 sh_2;
 assert(Hlen:l=Zlength ns)by(apply string_zero_is_end;[assumption|lia|assumption]);two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_6.
