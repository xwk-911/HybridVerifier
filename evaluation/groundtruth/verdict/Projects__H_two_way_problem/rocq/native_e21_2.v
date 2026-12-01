From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_21_2:twoway_strstr_entail_wit_21_2.
Proof. unfold twoway_strstr_entail_wit_21_2;right;intros;Exists ending_2;
 assert(Heq:EqRange hs ns off_2(Max2(Cut ms)mem)mem).
 { unfold Max2;rewrite Z.max_r by lia;apply eq_range_empty. }
 two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_21_2.
