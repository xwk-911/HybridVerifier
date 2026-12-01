From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
Lemma proof_of_twoway_strstr_entail_wit_2:twoway_strstr_entail_wit_2.
Proof. unfold twoway_strstr_entail_wit_2;right;intros;
 assert(Hn:l<Zlength ns)by(apply string_nonzero_before_end;[lia|assumption]);
 assert(Hh:l<Zlength hs)by(apply string_nonzero_before_end;[lia|assumption]);
 pose proof(string_payload_unsigned ns l ltac:(assumption)ltac:(lia))as Hbyte;
 pose proof(byte_table_bucket(Znth l(ns++[0])0)Hbyte)as Hbucket;
 rewrite(zdiv_equiv(Znth l(ns++[0])0)32)by lia;two_way_entailer;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_2.
