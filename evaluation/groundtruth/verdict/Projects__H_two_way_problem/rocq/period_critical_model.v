(* Criticality expressed by periods that cross the selected cut. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support critical_model skip_model plan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Definition CrossPeriod(word:list Z)(cut delta:Z):Prop:=
 forall index,0<=index<cut->cut<=index+delta<Zlength word->Znth index word 0=Znth(index+delta)word 0.
Lemma maximal_suffix_cross_large word direction cut delta:
 direction<>0->0<=cut<Zlength word->0<delta->
 (forall other,0<=other<Zlength word->LexGe word direction cut other)->
 CrossPeriod word cut delta->cut<delta.
Proof.
 intros Hdir Hcut Hdelta Hmax Hcross;destruct(Z_lt_ge_dec cut delta)as[Hlarge|Hsmall];[exact Hlarge|exfalso].
 destruct(Z_le_dec(cut+delta)(Zlength word))as[Hroom|Hshort].
 - apply(maximal_suffix_no_boundary_square word direction cut delta Hdir Hcut ltac:(lia)Hroom Hmax).
   intros j Hj;symmetry;replace(cut+j)with(cut-delta+j+delta)by lia;apply Hcross;lia.
 - destruct(Hmax(cut-delta)ltac:(lia))as[Hweak Htie].
   assert(Hprefix:forall j,0<=j<Z.min(Zlength word-cut)(Zlength word-(cut-delta))->
    Znth(cut+j)word 0=Znth(cut-delta+j)word 0).
   { intros j Hj;pose proof(Z.le_min_l(Zlength word-cut)(Zlength word-(cut-delta))).
     symmetry;replace(cut+j)with(cut-delta+j+delta)by lia;apply Hcross;lia. }
   specialize(Htie Hprefix);lia.
Qed.
Lemma opposite_maxima_cross_global word direction cut earlier delta:
 direction<>0->0<=earlier<=cut->cut<delta->
 (forall other,0<=other<Zlength word->LexGe word direction cut other)->
 (forall other,0<=other<Zlength word->LexGe word(-direction)earlier other)->
 CrossPeriod word cut delta->PeriodRange word 0(Zlength word)delta.
Proof.
 intros Hdir Hstarts Hdelta Hmax Hreverse Hcross.
 assert(Hall:forall index,0<=index->0<=index /\ index+delta<Zlength word->
  Znth index word 0=Znth(index+delta)word 0).
 { refine(Z_lt_induction(fun index=>0<=index /\ index+delta<Zlength word->Znth index word 0=Znth(index+delta)word 0)_).
   intros index IH Hindex;destruct(Z_lt_ge_dec index cut)as[Hleft|Hright].
   - apply Hcross;lia.
   - assert(Hbound:forall ordering start,
      0<=start<=index->
      (forall other,0<=other<Zlength word->LexGe word ordering start other)->
      ordering*Znth index word 0>=ordering*Znth(index+delta)word 0).
     { intros ordering start Hstart Hgreatest;destruct(Hgreatest(start+delta)ltac:(lia))as[Hweak Htie].
       specialize(Hweak(index-start));replace(start+(index-start))with index in Hweak by lia.
       replace(start+delta+(index-start))with(index+delta)in Hweak by lia.
       apply Hweak;[lia|];intros j Hj.
       replace(start+delta+j)with(start+j+delta)by lia;apply IH;lia. }
     pose proof(Hbound direction cut ltac:(lia)Hmax)as Hge.
     pose proof(Hbound(-direction)earlier ltac:(lia)Hreverse)as Hle;nia. }
 intros index Hindex;apply Hall;lia.
Qed.
Lemma candidate_cross_global word ms p delta:
 Candidate word ms p->0<delta->CrossPeriod word(Cut ms)delta->
 Cut ms<delta /\ PeriodRange word 0(Zlength word)delta.
Proof.
 intros Hcandidate Hdelta Hcross;destruct Hcandidate as[i[j[pi[pj[Hi[Hj Hchoice]]]]]].
 destruct Hi as[Hirange[Hicut[Hpi[Hiper[Himin Hilex]]]]].
 destruct Hj as[Hjrange[Hjcut[Hpj[Hjper[Hjmin Hjlex]]]]].
 destruct Hchoice as[[Hgt[Hms Hp]]|[Hle[Hms Hp]]];subst ms;subst p.
 - assert(Hlarge:Cut j<delta)by(apply(maximal_suffix_cross_large word(-1)(Cut j)delta);try assumption;lia).
   split;[exact Hlarge|];apply(opposite_maxima_cross_global word(-1)(Cut j)(Cut i)delta);try assumption;lia.
 - assert(Hlarge:Cut i<delta)by(apply(maximal_suffix_cross_large word 1(Cut i)delta);try assumption;lia).
   split;[exact Hlarge|];apply(opposite_maxima_cross_global word 1(Cut i)(Cut j)delta);try assumption;lia.
Qed.
Print Assumptions maximal_suffix_cross_large.
Print Assumptions opposite_maxima_cross_global.
Print Assumptions candidate_cross_global.
Lemma candidate_period_data word ms p:
 Candidate word ms p->
 1<=p<=Zlength word-Cut ms /\
 PeriodRange word(Cut ms)(Zlength word)p /\ MinimalPeriodRange word(Cut ms)(Zlength word)p.
Proof.
 intros[i[j[pi[pj[Hi[Hj Hchoice]]]]]].
 destruct Hchoice as[[Hgt[Hms Hp]]|[Hle[Hms Hp]]];subst ms;subst p;unfold Suffix in*;tauto.
Qed.
Lemma candidate_short_global_period word ms p delta:
 Candidate word ms p->0<delta<=Zlength word-Cut ms->
 PeriodRange word 0(Zlength word)delta->PeriodRange word 0(Zlength word)p.
Proof.
 intros Hcandidate Hdelta Hglobal.
 destruct(candidate_bounds word ms p Hcandidate)as[Hms[Hcut Hpbound]].
 destruct(candidate_period_data word ms p Hcandidate)as[Hp[Hperiod Hminimal]].
 assert(Hall:forall d,0<=d->0<d<=Zlength word-Cut ms->
  PeriodRange word 0(Zlength word)d->PeriodRange word 0(Zlength word)p).
 { refine(Z_lt_induction(fun d=>0<d<=Zlength word-Cut ms->PeriodRange word 0(Zlength word)d->PeriodRange word 0(Zlength word)p)_).
   intros d IH Hd Hcurrent.
   assert(Hdperiod:PeriodRange word(Cut ms)(Zlength word)d)by(intros j Hj;apply Hcurrent;lia).
   assert(Hpd:p<=d).
   { destruct(Z_le_dec p d);[assumption|exfalso;apply(Hminimal d ltac:(lia));exact Hdperiod]. }
   destruct(Z.eq_dec d p)as[Heq|Hlarger];[subst d;exact Hcurrent|].
   assert(Hcross:CrossPeriod word(Cut ms)(d-p)).
   { intros index Hindex Hshift.
     pose proof(Hcurrent index ltac:(lia))as Hfirst.
     pose proof(Hperiod(index+(d-p))ltac:(lia))as Hsecond.
     replace(index+(d-p)+p)with(index+d)in Hsecond by lia;congruence. }
   destruct(candidate_cross_global word ms p(d-p)Hcandidate ltac:(lia)Hcross)as[Hcutd Hreduced].
   apply(IH(d-p)ltac:(lia)ltac:(lia));exact Hreduced. }
 apply(Hall delta ltac:(lia)Hdelta);exact Hglobal.
Qed.
Print Assumptions candidate_period_data.
Print Assumptions candidate_short_global_period.
Lemma period_prefix_equal word cut p:
 0<=cut->0<=p->p+cut<=Zlength word->PeriodRange word 0(Zlength word)p->
 sublist 0 cut word=sublist p(p+cut)word.
Proof.
 intros Hcut Hp Hroom Hperiod;apply nth_ext with(d:=0)(d':=0).
 - apply Nat2Z.inj;rewrite <-!Zlength_correct;rewrite !Zlength_sublist by lia;lia.
 - intros index Hindex.
   assert(Hi:0<=Z.of_nat index<cut).
   { apply Nat2Z.inj_lt in Hindex;rewrite <-Zlength_correct in Hindex;rewrite Zlength_sublist in Hindex by lia;lia. }
   assert(Hlookup:Znth(Z.of_nat index)(sublist 0 cut word)0=Znth(Z.of_nat index)(sublist p(p+cut)word)0).
   { rewrite !Znth_sublist by lia;rewrite Z.add_0_r;apply Hperiod;lia. }
   unfold Znth in Hlookup;rewrite Nat2Z.id in Hlookup;exact Hlookup.
Qed.
Lemma prefix_and_suffix_period word cut p:
 0<=cut->0<=p->p+cut<=Zlength word->
 sublist 0 cut word=sublist p(p+cut)word->PeriodRange word cut(Zlength word)p->
 PeriodRange word 0(Zlength word)p.
Proof.
 intros Hcut Hp Hroom Hprefix Hsuffix index Hindex.
 destruct(Z_lt_ge_dec index cut)as[Hbefore|Hafter];[|apply Hsuffix;lia].
 apply(f_equal(fun l=>Znth index l 0))in Hprefix.
 rewrite !Znth_sublist in Hprefix by lia;rewrite Z.add_0_r in Hprefix;exact Hprefix.
Qed.
Lemma plan_periodic_data word ms p memory:
 Plan word ms p memory->0<memory->
 memory=Zlength word-p /\ 1<=p<=Zlength word /\ PeriodRange word 0(Zlength word)p /\ Cut ms<p.
Proof.
 intros[original[Hcandidate Hchoice]]Hmemory.
 destruct Hchoice as[[Heq[Hp Hmem]]|[Hneq[Hp Hmem]]];[|lia].
 subst original;pose proof(candidate_bounds word ms p Hcandidate)as[Hms[Hcut Hpbound]].
 destruct(candidate_period_data word ms p Hcandidate)as[Hperiodbound[Hsuffix Hminimal]].
 assert(Hglobal:PeriodRange word 0(Zlength word)p)by(eapply prefix_and_suffix_period;try eassumption;lia).
 assert(Hcross:CrossPeriod word(Cut ms)p)by(intros index Hindex Hshift;apply Hglobal;lia).
 destruct(candidate_cross_global word ms p p Hcandidate ltac:(lia)Hcross)as[Hlarge Hunused].
 repeat split;try assumption;lia.
Qed.
Lemma plan_no_short_cross word ms p memory:
 Plan word ms p memory->forall delta,0<delta<p->~CrossPeriod word(Cut ms)delta.
Proof.
 intros[original[Hcandidate Hchoice]]delta Hdelta Hcross.
 pose proof(candidate_bounds word ms original Hcandidate)as[Hms[Hcut Hpbound]].
 destruct(candidate_period_data word ms original Hcandidate)as[Horiginal[Hsuffix Hminimal]].
 destruct(candidate_cross_global word ms original delta Hcandidate ltac:(lia)Hcross)as[Hlarge Hglobal].
 destruct Hchoice as[[Heq[Hp Hmem]]|[Hneq[Hp Hmem]]].
 - apply(Hminimal delta ltac:(lia));intros index Hindex;apply Hglobal;lia.
 - assert(Hdshort:delta<=Zlength word-Cut ms).
   { rewrite Hp in Hdelta;destruct(Z_le_dec(Idx ms)(Zlength word-Idx ms-1))as[Hle|Hgt].
     - rewrite Z.max_r in Hdelta by lia;unfold Cut in*;lia.
     - rewrite Z.max_l in Hdelta by lia;unfold Cut in*;lia. }
   pose proof(candidate_short_global_period word ms original delta Hcandidate ltac:(lia)Hglobal)as Hfull.
   apply Hneq;apply period_prefix_equal;try assumption;lia.
Qed.
Lemma remembered_prefix_excludes_bad_last hay needle off p:
 0<=off->1<=p<=Zlength needle->0<Zlength needle-p->
 PeriodRange needle 0(Zlength needle)p->NoEarlier hay needle off->
 EqRange hay needle off 0(Zlength needle-p)->
 Znth(off+Zlength needle-1)hay 0<>Znth(Zlength needle-1)needle 0->
 NoEarlier hay needle(off+(Zlength needle-p)).
Proof.
 intros Hoff Hp Hmemory Hperiod Hearlier Hprefix Hbad candidate Hcandidate Hmatch.
 destruct(Z_lt_ge_dec candidate off)as[Hbefore|Hafter];[apply(Hearlier candidate ltac:(lia));exact Hmatch|].
 set(delta:=candidate-off).
 assert(Hdelta:0<=delta<Zlength needle-p)by(unfold delta;lia).
 pose proof(Hprefix(Zlength needle-p-1)ltac:(lia))as Hremembered.
 pose proof(substring_point hay needle candidate(Zlength needle-p-1-delta)Hmatch ltac:(lia))as Hsmall.
 pose proof(Hperiod(Zlength needle-p-1)ltac:(lia))as Htail.
 pose proof(Hperiod(Zlength needle-p-1-delta)ltac:(lia))as Hprevious.
 pose proof(substring_point hay needle candidate(Zlength needle-1-delta)Hmatch ltac:(lia))as Hlast.
 replace(candidate+(Zlength needle-p-1-delta))with(off+(Zlength needle-p-1))in Hsmall by(unfold delta;lia).
 replace(candidate+(Zlength needle-1-delta))with(off+Zlength needle-1)in Hlast by(unfold delta;lia).
 replace(Zlength needle-p-1+p)with(Zlength needle-1)in Htail by lia.
 replace(Zlength needle-p-1-delta+p)with(Zlength needle-1-delta)in Hprevious by lia;congruence.
Qed.
Print Assumptions period_prefix_equal.
Print Assumptions prefix_and_suffix_period.
Print Assumptions plan_periodic_data.
Print Assumptions plan_no_short_cross.
Print Assumptions remembered_prefix_excludes_bad_last.
Lemma plan_period_jump hay needle off ms p memory mismatch:
 Plan needle ms p memory->0<=off->0<=mismatch<Zlength needle->
 NoEarlier hay needle off->EqRange hay needle off(Cut ms)(Zlength needle)->
 Znth mismatch needle 0<>Znth(off+mismatch)hay 0->
 NoEarlier hay needle(off+p).
Proof.
 intros Hplan Hoff Hmismatch Hearlier Hright Hbad candidate Hcandidate Hmatch.
 destruct(Z_lt_ge_dec candidate off)as[Hbefore|Hafter];[apply(Hearlier candidate ltac:(lia));exact Hmatch|].
 set(delta:=candidate-off).
 assert(Hdelta:0<=delta<p)by(unfold delta;lia).
 destruct(Z.eq_dec delta 0)as[Hzero|Hpositive].
 - pose proof(substring_point hay needle candidate mismatch Hmatch Hmismatch)as Hpoint.
   replace(candidate+mismatch)with(off+mismatch)in Hpoint by(unfold delta in*;lia);contradiction.
 - apply(plan_no_short_cross needle ms p memory Hplan delta ltac:(lia)).
   intros index Hindex Hshift.
   pose proof(substring_point hay needle candidate index Hmatch ltac:(
    destruct Hplan as[original[Hcan Hchoice]];destruct(candidate_bounds needle ms original Hcan)as[Ha[Hb Hc]];lia))as Hpoint.
   pose proof(Hright(index+delta)ltac:(lia))as Hcurrent.
   replace(candidate+index)with(off+(index+delta))in Hpoint by(unfold delta;lia);congruence.
Qed.
Lemma plan_shifted_memory hay needle off ms p memory:
 Plan needle ms p memory->0<=memory->EqRange hay needle off(Cut ms)(Zlength needle)->
 EqRange hay needle(off+p)0 memory.
Proof.
 intros Hplan Hmemory Hright;destruct(Z.eq_dec memory 0)as[Hzero|Hpositive].
 - subst memory;apply eq_range_empty.
 - destruct(plan_periodic_data needle ms p memory Hplan ltac:(lia))as[Hmem[Hp[Hperiod Hcut]]].
   intros index Hindex;pose proof(Hperiod index ltac:(lia))as Heq.
   pose proof(Hright(p+index)ltac:(lia))as Hcurrent.
   replace(index+p)with(p+index)in Heq by lia.
   replace(off+p+index)with(off+(p+index))by lia;congruence.
Qed.
Print Assumptions plan_period_jump.
Print Assumptions plan_shifted_memory.
