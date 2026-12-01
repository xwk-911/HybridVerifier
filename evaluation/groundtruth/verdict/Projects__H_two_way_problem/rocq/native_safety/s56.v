From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_safety_wit_56:twoway_strstr_safety_wit_56.
Proof. unfold twoway_strstr_safety_wit_56;left;intros;
 pose proof(Z.rem_bound_pos(Znth(l-1)(sublist off(Zlength hs)hs++[0])0)(8*4)ltac:(lia)ltac:(lia));two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_safety_wit_56.
