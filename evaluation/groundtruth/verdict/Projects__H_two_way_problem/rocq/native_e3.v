From PVbench.Projects.H_two_way_problem.rocq Require Import native_support.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
From PVbench.Projects.H_two_way_problem.rocq Require Import bits_model.
Lemma proof_of_twoway_strstr_entail_wit_3:twoway_strstr_entail_wit_3.
Proof. unfold twoway_strstr_entail_wit_3;right;intros;
 rewrite(payload_byte ns l ltac:(lia))in *;
 change(8*4)with 32 in *;
 rewrite(zdiv_equiv(Znth l ns 0)32)by lia;
 rewrite(Z.rem_mod_nonneg(Znth l ns 0)32)by lia;
 rewrite native_single_bit_exact by(pose proof(Z.mod_pos_bound(Znth l ns 0)32 ltac:(lia));lia);
 pose proof(prepared_step ns l bs_2 sh_2 ltac:(lia)ltac:(lia)ltac:(assumption))as Hnext;
 unfold SetByte in Hnext;rewrite !Zlength_replace_Znth;two_way_entailer.
Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_3.
