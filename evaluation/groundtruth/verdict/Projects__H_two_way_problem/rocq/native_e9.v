From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_9:twoway_strstr_entail_wit_9.
Proof. unfold twoway_strstr_entail_wit_9;right;intros;
 pose proof(scan_exit ns 1 l ip jp k p PreH24 ltac:(lia));two_way_entailer. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_9.
