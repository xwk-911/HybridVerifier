From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
Lemma proof_of_twoway_strstr_entail_wit_1:twoway_strstr_entail_wit_1.
Proof. unfold twoway_strstr_entail_wit_1;right;intros;pose proof(prepared_initial ns);assert(Hbs:Zlength(repeat_Z 0 8)=8)by reflexivity;assert(Hsh:Zlength(repeat_Z 0 256)=256)by reflexivity;two_way_entailer. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_1.
