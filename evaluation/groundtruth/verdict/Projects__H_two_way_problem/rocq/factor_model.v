(* Mathematical consequences of completed scans and byte-string views. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import scan_model.
Import ListNotations.
Local Open Scope Z_scope.
Lemma scan_exit word direction len ip jp k p:
 Scan word direction len ip jp k p->len<=jp+k->Suffix word direction ip p.
Proof.
 intros Hscan Hexit.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hend:jp+k=Zlength word)by lia.
 assert(Hgap:p<=jp-Idx ip).
 { destruct(Z_le_dec p(jp-Idx ip));[assumption|].
   rewrite Z.mod_small in Hmod by lia;lia. }
 unfold Suffix;unfold Cut in*.
 split;[exact Hrange|].
 split;[lia|].
 split;[lia|].
 split;[rewrite <-Hend;exact Hperiod|].
 split;[rewrite <-Hend;exact Hminimal|].
 intros other Hother.
   destruct(Z_lt_ge_dec other(Idx ip+1))as[Hbefore|Hafter].
   + apply Hearlier;lia.
   + split;[|intros;lia].
     destruct(Z_le_dec other jp)as[Hupto|Hlater].
     * rewrite <-Hend;apply Hweak;lia.
     * assert(Hprevious:0<=other-p<=jp)by(unfold Cut in*;lia).
       intros q Hq Hequal.
       assert(Hq':0<=q /\ Idx ip+1+q<jp+k /\ other-p+q<jp+k)by lia.
       specialize(Hweak(other-p)Hprevious q Hq').
       assert(Hshift:forall r,0<=r<=q->Znth(other-p+r)word 0=Znth(other+r)word 0).
       { intros r Hr;replace(other+r)with(other-p+r+p)by lia;apply Hperiod;unfold Cut in*;lia. }
       rewrite <-Hshift by lia;apply Hweak.
       intros r Hr;rewrite Hshift by lia;apply Hequal;lia.
Qed.
Print Assumptions scan_exit.
From SimpleC.SL Require Import Mem SeparationLogic.
Import naive_C_Rules.
Lemma cut_native ip:
 0<=ip<=4294967295->unsigned_last_nbits(ip+1)32=Cut ip.
Proof.
 intros Hip;unfold Cut,Idx;destruct(Z.eqb_spec ip 4294967295)as[Heq|Hneq].
 - subst ip;change(unsigned_last_nbits(4294967295+1)32)with 0;reflexivity.
 - unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity.
Qed.
Print Assumptions cut_native.
Lemma suffix_payload_at hay off index:
 0<=off->0<=index->off+index<Zlength hay->
 Znth index(sublist off(Zlength hay)hay++[0])0=Znth(off+index)hay 0.
Proof.
 intros Hoff Hindex Hroom;rewrite payload_byte by(rewrite Zlength_sublist by lia;lia).
 rewrite Znth_sublist by lia;f_equal;lia.
Qed.
Print Assumptions suffix_payload_at.
Lemma grow_covers_length len:len<=Grow len.
Proof.
 unfold Grow;pose proof(Z.sub_lor_l_same_l 63 len)as Hdiff.
 assert(Hnonneg:0<=Z.land 63(Z.lnot len)).
 { apply Z.land_nonneg;left;lia. }
 lia.
Qed.
Print Assumptions grow_covers_length.
