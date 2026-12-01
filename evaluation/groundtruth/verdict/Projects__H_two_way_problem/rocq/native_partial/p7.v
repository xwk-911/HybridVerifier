From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import partial_support.
Lemma proof_of_twoway_strstr_partial_solve_wit_7:twoway_strstr_partial_solve_wit_7.
Proof. unfold twoway_strstr_partial_solve_wit_7;try left;intros;change(8*4)with 32 in *;try change(sizeof(UCHAR))with 1 in *;repeat rewrite Z.mul_1_r in *;try two_way_focus_array;try change(sizeof(UCHAR))with 1 in *;repeat rewrite Z.mul_1_r in *;try two_way_forget_uint;two_way_entailer;try lia;try assumption. Qed.
Print Assumptions proof_of_twoway_strstr_partial_solve_wit_7.
