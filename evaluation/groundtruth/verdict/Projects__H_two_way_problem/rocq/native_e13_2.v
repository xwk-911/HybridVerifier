From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_13_2:twoway_strstr_entail_wit_13_2.
Proof. unfold twoway_strstr_entail_wit_13_2;intros;exfalso;congruence. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_13_2.
