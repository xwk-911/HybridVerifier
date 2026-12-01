From PVbench.Projects.H_two_way_problem.rocq Require Import prepare_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma byte_bucket_digit_unique first second:
 first/32=second/32->first mod 32=second mod 32->first=second.
Proof. intros Hbucket Hdigit;pose proof(Z.div_mod first 32 ltac:(lia));pose proof(Z.div_mod second 32 ltac:(lia));lia. Qed.
Definition SetByte(bits:list Z)(value:Z):list Z:=
 replace_Znth(value/32)(Z.lor(Znth(value/32)bits 0)(2^(value mod 32)))bits.
Lemma set_byte_length bits value:Zlength(SetByte bits value)=Zlength bits.
Proof. unfold SetByte;apply Zlength_replace_Znth. Qed.
Lemma set_byte_bit bits value byte:
 Zlength bits=8->0<=value<256->0<=byte<256->
 Z.testbit(Znth(byte/32)(SetByte bits value)0)(byte mod 32)=
 orb(Z.testbit(Znth(byte/32)bits 0)(byte mod 32))(Z.eqb byte value).
Proof.
 intros Hlength Hvalue Hbyte;unfold SetByte.
 pose proof(byte_table_bucket value Hvalue)as Hvaluebucket;pose proof(byte_table_bucket byte Hbyte)as Hbytebucket.
 destruct(Z.eq_dec(byte/32)(value/32))as[Hsame|Hdifferent].
 - rewrite Hsame;rewrite Znth_replace_Znth_Same by lia.
   rewrite Z.lor_spec,Z.pow2_bits_eqb by(apply Z.mod_pos_bound;lia).
   f_equal.
   destruct(Z.eqb_spec(value mod 32)(byte mod 32))as[Hdigit|Hdigit];
   destruct(Z.eqb_spec byte value)as[Heq|Heq];try reflexivity.
   + exfalso;apply Heq;apply byte_bucket_digit_unique;[exact Hsame|symmetry;exact Hdigit].
   + exfalso;apply Hdigit;subst value;reflexivity.
 - rewrite Znth_replace_Znth_Diff by lia.
   destruct(Z.eqb_spec byte value)as[Heq|Heq];[subst value;contradiction|].
   rewrite Bool.orb_false_r;reflexivity.
Qed.
Lemma preprocessing_prefix_next word index:
 0<=index<Zlength word->sublist 0(index+1)word=sublist 0 index word++[Znth index word 0].
Proof. intros Hindex;rewrite(sublist_split 0(index+1)index word)by lia;rewrite(sublist_single 0 index word)by exact Hindex;reflexivity. Qed.
Print Assumptions byte_bucket_digit_unique.
Print Assumptions set_byte_length.
Print Assumptions set_byte_bit.
Print Assumptions preprocessing_prefix_next.
Lemma prepared_step word index bits shifts:
 0<=index<Zlength word->0<=Znth index word 0<256->Prepared word index bits shifts->
 Prepared word(index+1)(SetByte bits(Znth index word 0))(replace_Znth(Znth index word 0)(index+1)shifts).
Proof.
 intros Hindex Hvalue[Hbits[Hshifts Hprepared]].
 split;[rewrite set_byte_length;exact Hbits|];split;[rewrite Zlength_replace_Znth;exact Hshifts|].
 intros byte Hbyte;rewrite preprocessing_prefix_next by exact Hindex.
 destruct(Hprepared byte Hbyte)as[Hbit Hshift];split.
 - rewrite(set_byte_bit bits(Znth index word 0)byte Hbits Hvalue Hbyte),Bool.orb_true_iff,Z.eqb_eq,Hbit,in_app_iff.
   cbn[In];split;intros[Hprevious|Hnew];try(tauto);[right;left;symmetry;exact Hnew|].
   destruct Hnew as[Hnew|Hfalse];[right;symmetry;exact Hnew|contradiction].
 - destruct(Z.eq_dec byte(Znth index word 0))as[Heq|Hne].
   + subst byte;rewrite Znth_replace_Znth_Same by lia;rewrite last_shift_append,Z.eqb_refl.
     rewrite Zlength_sublist by lia;lia.
   + rewrite Znth_replace_Znth_Diff by lia;rewrite Hshift,last_shift_append.
     destruct(Z.eqb_spec(Znth index word 0)byte)as[Heq|Hdifferent];[symmetry in Heq;contradiction|reflexivity].
Qed.
From SimpleC.SL Require Import IntLib.
Lemma native_single_bit_exact index:
 0<=index<32->unsigned_last_nbits(Z.shiftl 1 index)32=2^index.
Proof.
 intros Hindex;unfold unsigned_last_nbits;rewrite Z.shiftl_1_l;apply Z.mod_small.
 split;[apply Z.pow_nonneg;lia|apply Z.pow_lt_mono_r;lia].
Qed.
Print Assumptions prepared_step.
Print Assumptions native_single_bit_exact.
