From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_safety_wit_41:twoway_strstr_safety_wit_41.
Proof. unfold twoway_strstr_safety_wit_41;try left;intros;two_way_entailer;try lia. Qed.
Print Assumptions proof_of_twoway_strstr_safety_wit_41.
