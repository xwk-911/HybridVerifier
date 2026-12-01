From PVbench.Projects.H_two_way_problem.rocq Require Import factor_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_12_2:twoway_strstr_entail_wit_12_2.
Proof. unfold twoway_strstr_entail_wit_12_2;right;intros;
 pose proof(scan_exit ns (-1)l ip_2 jp k p_2 PreH26 ltac:(lia))as Hr;
 pose proof PreH25 as Hf;destruct Hf as[Hmsrange[Hmscut[Hmsp Hrest]]];
 pose proof(cut_native ip_2 ltac:(lia))as Hip;pose proof(cut_native ms Hmsrange)as Hms;
 assert(Hcand:Candidate ns ms p0).
 { unfold Candidate;exists ms,ip_2,p0,p_2;split;[exact PreH25|];split;[exact Hr|];right;repeat split;try reflexivity;lia. }
 two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_12_2.
