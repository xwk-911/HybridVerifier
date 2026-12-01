(* Basic facts for the supplied unsigned-byte strings and first-match result. *)
Require Export Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Lia.
From AUXLib Require Export ListLib.
From PVbench.Projects.H_two_way_problem.rocq Require Export helper_lib spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Lemma nonzero_byte_at word index:
 nonzero_bytes word->0<=index<Zlength word->0<Znth index word 0<256.
Proof.
 intros Hword Hindex;unfold nonzero_bytes in Hword;rewrite Forall_forall in Hword;apply Hword.
 unfold Znth;apply nth_In;rewrite Zlength_correct in Hindex;lia.
Qed.
Lemma payload_byte word index:
 0<=index<Zlength word->Znth index(word++[0])0=Znth index word 0.
Proof. intros Hindex;apply app_Znth1;exact Hindex. Qed.
Lemma string_terminator word:Znth(Zlength word)(word++[0])0=0.
Proof. rewrite app_Znth2 by lia;rewrite Z.sub_diag;reflexivity. Qed.
Lemma string_nonzero_before_end word index:
 0<=index<=Zlength word->Znth index(word++[0])0<>0->index<Zlength word.
Proof. intros Hindex Hnz;destruct(Z.eq_dec index(Zlength word))as[->|Hne];[rewrite string_terminator in Hnz;contradiction|lia]. Qed.
Lemma string_zero_is_end word index:
 nonzero_bytes word->0<=index<=Zlength word->Znth index(word++[0])0=0->index=Zlength word.
Proof.
 intros Hword Hindex Hzero;destruct(Z.eq_dec index(Zlength word))as[->|Hne];[reflexivity|].
 rewrite payload_byte in Hzero by lia;pose proof(nonzero_byte_at word index Hword ltac:(lia));lia.
Qed.
Lemma string_payload_unsigned word index:
 nonzero_bytes word->0<=index<Zlength word->0<=Znth index(word++[0])0<256.
Proof. intros Hword Hindex;rewrite payload_byte by exact Hindex;pose proof(nonzero_byte_at word index Hword Hindex);lia. Qed.
Lemma byte_table_bucket byte:0<=byte<256->0<=byte/32<8.
Proof. intros Hbyte;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. Qed.
Lemma no_earlier_initial hay needle:NoEarlier hay needle 0.
Proof. intros index Hindex;lia. Qed.
Lemma substring_requires_room hay needle index:
 substring_at hay needle index->0<=index /\index+Zlength needle<=Zlength hay.
Proof. intros[Hindex[Hroom Hmatch]];split;assumption. Qed.
Lemma no_match_if_needle_longer hay needle:
 Zlength hay<Zlength needle->forall index,~substring_at hay needle index.
Proof. intros Hlength index Hmatch;destruct(substring_requires_room hay needle index Hmatch);lia. Qed.
Lemma no_match_result hay needle base:
 (forall index,~substring_at hay needle index)->strstr_result hay needle base 0.
Proof. intros Hnone;left;split;[reflexivity|exact Hnone]. Qed.
Lemma eq_range_empty hay needle off point:EqRange hay needle off point point.
Proof. intros index Hindex;lia. Qed.
Lemma eq_range_extend_right hay needle off lo hi:
 EqRange hay needle off lo hi->Znth hi needle 0=Znth(off+hi)hay 0->EqRange hay needle off lo(hi+1).
Proof. intros Hrange Hnext index Hindex;destruct(Z.eq_dec index hi)as[->|Hne];[exact Hnext|apply Hrange;lia]. Qed.
Lemma eq_range_extend_left hay needle off lo hi:
 EqRange hay needle off lo hi->Znth(lo-1)needle 0=Znth(off+(lo-1))hay 0->EqRange hay needle off(lo-1)hi.
Proof. intros Hrange Hnext index Hindex;destruct(Z.eq_dec index(lo-1))as[->|Hne];[exact Hnext|apply Hrange;lia]. Qed.
Print Assumptions nonzero_byte_at.
Print Assumptions payload_byte.
Print Assumptions string_terminator.
Print Assumptions string_nonzero_before_end.
Print Assumptions string_zero_is_end.
Print Assumptions string_payload_unsigned.
Print Assumptions byte_table_bucket.
Print Assumptions no_earlier_initial.
Print Assumptions substring_requires_room.
Print Assumptions no_match_if_needle_longer.
Print Assumptions no_match_result.
Print Assumptions eq_range_empty.
Print Assumptions eq_range_extend_right.
Print Assumptions eq_range_extend_left.
