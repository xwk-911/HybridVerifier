(* Border comparison gives the common equal/decreasing extension argument. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model period_model factor_model scan_pivot_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma period_range_restrict word lo shorter longer p:
 shorter<=longer->PeriodRange word lo longer p->PeriodRange word lo shorter p.
Proof. intros Hbound Hperiod j Hj;apply Hperiod;lia. Qed.
Lemma maximal_prefix_border_next word direction lo hi p q:
 0<p<=q->q<=hi-lo->
 PeriodRange word lo hi p->PeriodRange word lo hi q->
 (forall other,lo<=other<hi->WeakLexGe word direction lo other hi)->
 direction*Znth(hi-q)word 0>=direction*Znth(hi-p)word 0.
Proof.
 intros Hpq Hlength Hp Hq Hweak.
 specialize(Hweak(lo+q-p)ltac:(lia)(hi-lo-q)).
 replace(lo+(hi-lo-q))with(hi-q)in Hweak by lia.
 replace(lo+q-p+(hi-lo-q))with(hi-p)in Hweak by lia.
 apply Hweak;[lia|];intros j Hj.
 pose proof(Hq(lo+j)ltac:(lia))as Hborder.
 pose proof(Hp(lo+q-p+j)ltac:(lia))as Hshift.
 replace(lo+j+q)with(lo+q+j)in Hborder by lia.
 replace(lo+q-p+j+p)with(lo+q+j)in Hshift by lia;congruence.
Qed.
Lemma maximal_prefix_extend word direction lo hi p:
 0<p<=hi-lo->
 PeriodRange word lo hi p->MinimalPeriodRange word lo hi p->
 (forall other,lo<=other<hi->WeakLexGe word direction lo other hi)->
 direction*Znth hi word 0<=direction*Znth(hi-p)word 0->
 forall other,lo<=other<hi+1->WeakLexGe word direction lo other(hi+1).
Proof.
 intros Hpbound Hperiod Hminimal Hweak Hnext other Hother index Hindex Hequal.
 destruct(Z.eq_dec other lo)as[Heq|Hdifferent];[subst other;lia|].
 assert(Hlarger:lo<other)by lia.
 destruct(Z_lt_ge_dec(other+index)hi)as[Hinside|Hendpoint].
 - apply(Hweak other ltac:(lia)index);[lia|exact Hequal].
 - assert(Hend:other+index=hi)by lia.
   set(q:=other-lo).
   assert(Hqrange:0<q<=hi-lo)by(unfold q;lia).
   assert(Hq:PeriodRange word lo hi q).
   { intros j Hj;replace j with(lo+(j-lo))by lia.
     replace(lo+(j-lo)+q)with(other+(j-lo))by(unfold q;lia).
     apply Hequal;unfold q in*;lia. }
   assert(Hpq:p<=q).
   { destruct(Z_le_dec p q);[assumption|exfalso;apply(Hminimal q ltac:(lia));exact Hq]. }
   pose proof(maximal_prefix_border_next word direction lo hi p q ltac:(lia)ltac:(lia)Hperiod Hq Hweak)as Hbound.
   replace(hi-q)with(lo+index)in Hbound by(unfold q;lia).
   rewrite Hend;lia.
Qed.
Lemma decreasing_prefix_unbordered word direction lo hi p:
 0<p<=hi-lo->
 PeriodRange word lo hi p->MinimalPeriodRange word lo hi p->
 (forall other,lo<=other<hi->WeakLexGe word direction lo other hi)->
 direction*Znth hi word 0<direction*Znth(hi-p)word 0->
 MinimalPeriodRange word lo(hi+1)(hi-lo+1).
Proof.
 intros Hpbound Hperiod Hminimal Hweak Hnext q Hq Hnewperiod.
 assert(Hold:PeriodRange word lo hi q)by(eapply period_range_restrict with(longer:=hi+1);[lia|exact Hnewperiod]).
 assert(Hpq:p<=q).
 { destruct(Z_le_dec p q);[assumption|exfalso;apply(Hminimal q ltac:(lia));exact Hold]. }
 pose proof(maximal_prefix_border_next word direction lo hi p q ltac:(lia)ltac:(lia)Hperiod Hold Hweak)as Hbound.
 pose proof(Hnewperiod(hi-q)ltac:(lia))as Heq.
 replace(hi-q+q)with hi in Heq by lia;rewrite Heq in Hbound;lia.
Qed.
Print Assumptions period_range_restrict.
Print Assumptions maximal_prefix_border_next.
Print Assumptions maximal_prefix_extend.
Print Assumptions decreasing_prefix_unbordered.
Lemma scan_weak_all word direction len ip jp k p:
 Scan word direction len ip jp k p->
 forall other,0<=other<jp+k->WeakLexGe word direction(Cut ip)other(jp+k).
Proof.
 intros Hscan other Hother.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hgap:p<=jp-Idx ip).
 { destruct(Z_le_dec p(jp-Idx ip));[assumption|];rewrite Z.mod_small in Hmod by lia;lia. }
 destruct(Z_le_dec other jp)as[Hupto|Hlater];[apply Hweak;lia|].
 assert(Hprevious:0<=other-p<=jp)by(unfold Cut in*;lia).
 intros q Hq Hequal.
 assert(Hq':0<=q /\ Cut ip+q<jp+k /\ other-p+q<jp+k)by lia.
 specialize(Hweak(other-p)Hprevious q Hq').
 assert(Hshift:forall r,0<=r<=q->Znth(other-p+r)word 0=Znth(other+r)word 0).
 { intros r Hr;replace(other+r)with(other-p+r+p)by lia;apply Hperiod;unfold Cut in*;lia. }
 rewrite <-Hshift by lia;apply Hweak;intros r Hr;rewrite Hshift by lia;apply Hequal;lia.
Qed.
Lemma period_iterated word lo hi p base steps:
 PeriodRange word lo hi p->0<p->lo<=base->base+Z.of_nat steps*p<hi->
 Znth base word 0=Znth(base+Z.of_nat steps*p)word 0.
Proof.
 intros Hperiod Hp;induction steps as[|steps IH];intros Hbase Hend.
 - cbn;rewrite Z.add_0_r;reflexivity.
 - rewrite Nat2Z.inj_succ in*.
   assert(Hprevious:base+Z.of_nat steps*p<hi)by nia.
   transitivity(Znth(base+Z.of_nat steps*p)word 0);[apply IH;assumption|].
   replace(base+Z.succ(Z.of_nat steps)*p)with(base+Z.of_nat steps*p+p)by ring.
   apply Hperiod;split;nia.
Qed.
Lemma period_congruent word lo hi p first second:
 PeriodRange word lo hi p->0<p->lo<=first<=second->second<hi->
 (second-first)mod p=0->Znth first word 0=Znth second word 0.
Proof.
 intros Hperiod Hp Hbounds Hroom Hmod.
 apply Z.mod_divide in Hmod;[|lia];destruct Hmod as[steps Hsteps].
 assert(Hsteps_nonnegative:0<=steps)by nia.
 pose proof(period_iterated word lo hi p first(Z.to_nat steps)Hperiod Hp ltac:(lia))as Heq.
 rewrite Z2Nat.id in Heq by exact Hsteps_nonnegative.
 replace(first+steps*p)with second in Heq by nia;apply Heq;exact Hroom.
Qed.
Print Assumptions scan_weak_all.
Print Assumptions period_iterated.
Print Assumptions period_congruent.
Lemma scan_predecessor_equal word direction len ip jp k p:
 Scan word direction len ip jp k p->
 Znth(jp+k-p)word 0=Znth(Idx ip+k)word 0.
Proof.
 intros Hscan.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hgap:p<=jp-Idx ip).
 { destruct(Z_le_dec p(jp-Idx ip));[assumption|];rewrite Z.mod_small in Hmod by lia;lia. }
 symmetry;apply(period_congruent word(Cut ip)(jp+k)p(Idx ip+k)(jp+k-p)Hperiod);try(unfold Cut in*;lia).
 replace(jp+k-p-(Idx ip+k))with((jp-Idx ip)+(-1)*p)by lia.
 rewrite Z.mod_add by lia;exact Hmod.
Qed.
Lemma period_range_append_equal word lo hi p:
 PeriodRange word lo hi p->Znth(hi-p)word 0=Znth hi word 0->PeriodRange word lo(hi+1)p.
Proof.
 intros Hperiod Hend j Hj;destruct(Z.eq_dec(j+p)hi)as[Heq|Hne].
 - replace j with(hi-p)by lia;replace(hi-p+p)with hi by lia;exact Hend.
 - apply Hperiod;lia.
Qed.
Lemma scan_weak_extend word direction len ip jp k p:
 Scan word direction len ip jp k p->jp+k<len->
 direction*Znth(jp+k)word 0<=direction*Znth(Idx ip+k)word 0->
 forall other,0<=other<jp+k+1->WeakLexGe word direction(Cut ip)other(jp+k+1).
Proof.
 intros Hscan Hloop Hnext.
 pose proof(scan_weak_all word direction len ip jp k p Hscan)as Hall.
 pose proof(scan_predecessor_equal word direction len ip jp k p Hscan)as Heq.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hgap:p<=jp-Idx ip).
 { destruct(Z_le_dec p(jp-Idx ip));[assumption|];rewrite Z.mod_small in Hmod by lia;lia. }
 intros other Hother;destruct(Z_lt_ge_dec other(Cut ip))as[Hbefore|Hafter].
 - destruct(Hearlier other ltac:(lia))as[Hfull Htie];eapply weak_lex_restrict with(longer:=Zlength word);[lia|exact Hfull].
 - apply(maximal_prefix_extend word direction(Cut ip)(jp+k)p).
   + unfold Cut in*;lia.
   + exact Hperiod.
   + exact Hminimal.
   + intros earlier Hearlierbound;apply Hall;unfold Cut in*;lia.
   + rewrite Heq;exact Hnext.
   + unfold Cut in*;lia.
Qed.
Print Assumptions scan_predecessor_equal.
Print Assumptions period_range_append_equal.
Print Assumptions scan_weak_extend.
Lemma scan_equal_extend word direction len ip jp k p:
 Scan word direction len ip jp k p->jp+k<len->k<p->
 Znth(Idx ip+k)word 0=Znth(jp+k)word 0->
 Scan word direction len ip jp(k+1)p.
Proof.
 intros Hscan Hloop Hkp Hletter.
 pose proof(scan_predecessor_equal word direction len ip jp k p Hscan)as Hpred.
 pose proof(scan_weak_extend word direction len ip jp k p Hscan Hloop ltac:(rewrite <-Hletter;lia))as Hweaknext.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hperiodnext:PeriodRange word(Cut ip)(jp+k+1)p).
 { apply period_range_append_equal;[exact Hperiod|];rewrite Hpred;exact Hletter. }
 pose proof(minimal_period_extend word(Cut ip)(jp+k)(jp+k+1)p Hminimal ltac:(lia))as Hminimalnext.
 unfold Scan;replace(jp+(k+1))with(jp+k+1)by lia.
 split;[exact Hrange|];split;[exact Hidx|];split;[exact Hj|];split;[lia|];split;[lia|];split;[exact Hp|];split;[exact Hlen|];split;[exact Hmod|].
 split.
 - intros j Hbound;destruct(Z.eq_dec j k)as[Heq|Hne];[subst j;exact Hletter|apply Hmatch;lia].
 - split;[exact Hperiodnext|];split;[exact Hminimalnext|];split;[intros s Hs;apply Hweaknext;lia|exact Hearlier].
Qed.
Lemma scan_equal_period word direction len ip jp p:
 Scan word direction len ip jp p p->jp+p<len->
 Znth(Idx ip+p)word 0=Znth(jp+p)word 0->
 Scan word direction len ip(jp+p)1 p.
Proof.
 intros Hscan Hloop Hletter.
 pose proof(scan_predecessor_equal word direction len ip jp p p Hscan)as Hpred.
 pose proof(scan_weak_extend word direction len ip jp p p Hscan Hloop ltac:(rewrite <-Hletter;lia))as Hweaknext.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hperiodnext:PeriodRange word(Cut ip)(jp+p+1)p).
 { apply period_range_append_equal;[exact Hperiod|];rewrite Hpred;exact Hletter. }
 pose proof(minimal_period_extend word(Cut ip)(jp+p)(jp+p+1)p Hminimal ltac:(lia))as Hminimalnext.
 unfold Scan.
 split;[exact Hrange|];split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[exact Hp|];split;[exact Hlen|].
 split.
 - replace(jp+p-Idx ip)with((jp-Idx ip)+1*p)by lia;rewrite Z.mod_add by lia;exact Hmod.
 - split;[intros j Hbound;lia|];split;[exact Hperiodnext|];split;[exact Hminimalnext|];split;[intros s Hs;apply Hweaknext;lia|exact Hearlier].
Qed.
Lemma scan_losing_extend word direction len ip jp k p:
 Scan word direction len ip jp k p->jp+k<len->
 direction*Znth(jp+k)word 0<direction*Znth(Idx ip+k)word 0->
 Scan word direction len ip(jp+k)1(jp+k-Idx ip).
Proof.
 intros Hscan Hloop Hletter.
 pose proof(scan_predecessor_equal word direction len ip jp k p Hscan)as Hpred.
 pose proof(scan_weak_all word direction len ip jp k p Hscan)as Hall.
 pose proof(scan_weak_extend word direction len ip jp k p Hscan Hloop ltac:(lia))as Hweaknext.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hgap:p<=jp-Idx ip).
 { destruct(Z_le_dec p(jp-Idx ip));[assumption|];rewrite Z.mod_small in Hmod by lia;lia. }
 assert(Hminimalnext:MinimalPeriodRange word(Cut ip)(jp+k+1)(jp+k-Idx ip)).
 { replace(jp+k-Idx ip)with((jp+k)-Cut ip+1)by(unfold Cut;lia).
   apply(decreasing_prefix_unbordered word direction(Cut ip)(jp+k)p).
   - unfold Cut in*;lia.
   - exact Hperiod.
   - exact Hminimal.
   - intros other Hother;apply Hall;unfold Cut in*;lia.
   - rewrite Hpred;exact Hletter. }
 unfold Scan.
 split;[exact Hrange|];split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[exact Hlen|].
 split;[apply Z.mod_same;lia|].
 split;[intros j Hbound;lia|].
 split;[intros j Hbound;unfold Cut in*;lia|].
 split;[exact Hminimalnext|];split;[intros s Hs;apply Hweaknext;lia|exact Hearlier].
Qed.
Print Assumptions scan_equal_extend.
Print Assumptions scan_equal_period.
Print Assumptions scan_losing_extend.
Lemma encoded_index_sum ip amount:
 0<=ip<=4294967295->0<=Idx ip+amount<=4294967295->
 unsigned_last_nbits(ip+amount)32=Idx ip+amount.
Proof.
 intros Hip Hsum;unfold Idx in*;unfold unsigned_last_nbits;change(2^32)with 4294967296.
 destruct(Z.eqb_spec ip 4294967295)as[Heq|Hne].
 - subst ip;replace(4294967295+amount)with((amount-1)+1*4294967296)by lia.
   rewrite Z.mod_add by lia;rewrite Z.mod_small by lia;lia.
 - rewrite Z.mod_small by lia;reflexivity.
Qed.
Print Assumptions encoded_index_sum.
