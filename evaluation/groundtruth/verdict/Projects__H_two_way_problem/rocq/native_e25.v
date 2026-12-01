From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_25:twoway_strstr_entail_wit_25.
Proof. unfold twoway_strstr_entail_wit_25;right;intros;Exists ending_2;
 pose proof(string_zero_is_end ns k PreH3 ltac:(lia)PreH1)as Hk;
 assert(Heq:EqRange hs ns off_2(unsigned_last_nbits(ms+1)32)(Cut ms)).
 { rewrite PreH25;apply eq_range_empty. }
 subst k;two_way_entailer;try assumption;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_25.
