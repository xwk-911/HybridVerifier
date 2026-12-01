(* Byte-set and last-occurrence jumps exclude every skipped match position. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support bits_model factor_model prepare_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma land_single_zero word digit:
 0<=digit->Z.land word(2^digit)=0->Z.testbit word digit=false.
Proof.
 intros Hdigit Hzero;apply(f_equal(fun n=>Z.testbit n digit))in Hzero.
 rewrite Z.land_spec,Z.pow2_bits_eqb,Z.eqb_refl,Bool.andb_true_r,Z.testbit_0_l in Hzero by lia;exact Hzero.
Qed.
Lemma prepared_byte_absent needle bits shifts byte:
 Prepared needle(Zlength needle)bits shifts->0<=byte<256->
 Z.testbit(Znth(byte/32)bits 0)(byte mod 32)=false->~In byte needle.
Proof.
 intros[Hb[Hs Hprepared]]Hbyte Hbit Hin.
 destruct(Hprepared byte Hbyte)as[Hset Hshift].
 rewrite(sublist_self needle(Zlength needle)eq_refl)in Hset.
 apply Hset in Hin;congruence.
Qed.
Lemma znth_in_bounds word index:
 0<=index<Zlength word->In(Znth index word 0)word.
Proof. intros Hindex;unfold Znth;apply nth_In;rewrite Zlength_correct in Hindex;lia. Qed.
Lemma substring_point hay needle off index:
 substring_at hay needle off->0<=index<Zlength needle->
 Znth index needle 0=Znth(off+index)hay 0.
Proof.
 intros[Hoff[Hroom Heq]]Hindex;rewrite <-Heq;rewrite Znth_sublist by lia;f_equal;lia.
Qed.
Lemma absent_byte_jump hay needle off:
 0<Zlength needle->0<=off->NoEarlier hay needle off->
 ~In(Znth(off+Zlength needle-1)hay 0)needle->
 NoEarlier hay needle(off+Zlength needle).
Proof.
 intros Hlen Hoff Hearlier Habsent candidate Hcandidate Hmatch.
 destruct(Z_lt_ge_dec candidate off)as[Hbefore|Hafter];[apply(Hearlier candidate ltac:(lia));exact Hmatch|].
 set(index:=off+Zlength needle-1-candidate).
 assert(Hindex:0<=index<Zlength needle)by(unfold index;lia).
 pose proof(substring_point hay needle candidate index Hmatch Hindex)as Hpoint.
 replace(candidate+index)with(off+Zlength needle-1)in Hpoint by(unfold index;lia).
 apply Habsent;rewrite <-Hpoint;apply znth_in_bounds;exact Hindex.
Qed.
Print Assumptions land_single_zero.
Print Assumptions prepared_byte_absent.
Print Assumptions znth_in_bounds.
Print Assumptions substring_point.
Print Assumptions absent_byte_jump.
Lemma last_shift_facts word byte:
 0<=LastShift word byte<=Zlength word /\
 (LastShift word byte=0<->~In byte word) /\
 (forall index,0<=index<Zlength word->Znth index word 0=byte->index<LastShift word byte).
Proof.
 induction word using rev_ind.
 - change(0<=0<=0 /\ (0=0<->~In byte[]) /\ (forall index,0<=index<0->Znth index[]0=byte->index<0));repeat split;intros;try lia;tauto.
 - destruct IHword as[Hrange[Hnone Hlast]].
   rewrite last_shift_append,Zlength_app;change(Zlength[x])with 1.
   pose proof(Zlength_nonneg word)as Hlen.
   destruct(Z.eqb_spec x byte)as[Heq|Hneq].
   + subst x;split;[lia|];split.
     * split;intros H;[lia|exfalso;apply H;apply in_or_app;right;cbn;auto].
     * intros index Hindex Hvalue;lia.
   + split;[lia|];split.
     * rewrite in_app_iff;cbn;rewrite Hnone;tauto.
     * intros index Hindex Hvalue.
       destruct(Z_lt_ge_dec index(Zlength word))as[Hbefore|Hafter].
       -- rewrite app_Znth1 in Hvalue by lia;apply Hlast;[lia|exact Hvalue].
       -- assert(Heq:index=Zlength word)by lia;subst index.
          rewrite app_Znth2 in Hvalue by lia;rewrite Z.sub_diag in Hvalue;cbn in Hvalue;contradiction.
Qed.
Print Assumptions last_shift_facts.
Lemma prepared_shift_value needle bits shifts byte:
 Prepared needle(Zlength needle)bits shifts->0<=byte<256->Znth byte shifts 0=LastShift needle byte.
Proof.
 intros[Hb[Hs Hprepared]]Hbyte;destruct(Hprepared byte Hbyte)as[Hset Hshift].
 rewrite(sublist_self needle(Zlength needle)eq_refl)in Hshift;exact Hshift.
Qed.
Lemma last_byte_jump hay needle off:
 0<Zlength needle->0<=off->NoEarlier hay needle off->
 NoEarlier hay needle(off+Zlength needle-LastShift needle(Znth(off+Zlength needle-1)hay 0)).
Proof.
 intros Hlen Hoff Hearlier candidate Hcandidate Hmatch.
 destruct(Z_lt_ge_dec candidate off)as[Hbefore|Hafter];[apply(Hearlier candidate ltac:(lia));exact Hmatch|].
 set(byte:=Znth(off+Zlength needle-1)hay 0);fold byte in Hcandidate.
 destruct(last_shift_facts needle byte)as[Hbounds[Hnone Hlast]].
 set(index:=off+Zlength needle-1-candidate).
 assert(Hindex:0<=index<Zlength needle)by(unfold index in*;lia).
 pose proof(substring_point hay needle candidate index Hmatch Hindex)as Hpoint.
 replace(candidate+index)with(off+Zlength needle-1)in Hpoint by(unfold index;lia).
 assert(Hless:index<LastShift needle byte)by(apply Hlast;assumption).
 unfold index in Hless;lia.
Qed.
Print Assumptions prepared_shift_value.
Print Assumptions last_byte_jump.
