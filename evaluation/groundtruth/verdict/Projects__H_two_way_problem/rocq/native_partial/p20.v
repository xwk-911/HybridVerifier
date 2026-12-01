From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import partial_support.
Lemma proof_of_twoway_strstr_partial_solve_wit_20:twoway_strstr_partial_solve_wit_20.
Proof. unfold twoway_strstr_partial_solve_wit_20,twoway_strstr_partial_solve_wit_20_aux;intros;Exists p;two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_partial_solve_wit_20.
