(* Least-positive-period certificates needed by the actual Two-Way shifts. *)
From PVbench.Projects.H_two_way_problem.rocq Require Export string_model.
Import ListNotations.
Local Open Scope Z_scope.
Lemma minimal_period_one word lo hi:MinimalPeriodRange word lo hi 1.
Proof. intros q Hq;lia. Qed.
Lemma minimal_period_extend word lo hi later p:
 MinimalPeriodRange word lo hi p->hi<=later->MinimalPeriodRange word lo later p.
Proof.
 intros Hminimal Hlater q Hq Hperiod;apply(Hminimal q Hq).
 intros index[Hlo Hhi];apply Hperiod;split;lia.
Qed.
Lemma minimal_period_unique word lo hi p q:
 1<=p->1<=q->MinimalPeriodRange word lo hi p->MinimalPeriodRange word lo hi q->
 PeriodRange word lo hi p->PeriodRange word lo hi q->p=q.
Proof.
 intros Hp Hq Hminp Hminq Hperp Hperq;destruct(Z_lt_dec p q)as[Hlt|Hge].
 - exfalso;apply(Hminq p ltac:(lia));exact Hperp.
 - destruct(Z_lt_dec q p)as[Hlt|Hgeq];[exfalso;apply(Hminp q ltac:(lia));exact Hperq|lia].
Qed.
Lemma ababa_suffix_period_two:PeriodRange[97;98;97;98;97]1 5 2.
Proof.
 intros index[Hlo Hhi];assert(index=1\/index=2)by lia;destruct H as[Hone|Htwo];subst index;reflexivity.
Qed.
Lemma ababa_rejects_old_period_four:~MinimalPeriodRange[97;98;97;98;97]1 5 4.
Proof. intros Hmin;apply(Hmin 2 ltac:(lia));exact ababa_suffix_period_two. Qed.
Lemma scan_has_minimal_period word direction len ip jp k p:
 Scan word direction len ip jp k p->MinimalPeriodRange word(Cut ip)(jp+k)p.
Proof. unfold Scan;intros Hscan;decompose[and]Hscan;assumption. Qed.
Lemma suffix_has_minimal_period word direction ip p:
 Suffix word direction ip p->MinimalPeriodRange word(Cut ip)(Zlength word)p.
Proof. unfold Suffix;intros Hsuffix;decompose[and]Hsuffix;assumption. Qed.
Print Assumptions minimal_period_one.
Print Assumptions minimal_period_extend.
Print Assumptions minimal_period_unique.
Print Assumptions ababa_suffix_period_two.
Print Assumptions ababa_rejects_old_period_four.
Print Assumptions scan_has_minimal_period.
Print Assumptions suffix_has_minimal_period.

Lemma scan_resolves_earlier_suffixes word direction len ip jp k p:
 Scan word direction len ip jp k p->forall other,0<=other<Cut ip->LexGe word direction(Cut ip)other.
Proof. unfold Scan;intros Hscan;decompose[and]Hscan;assumption. Qed.
Lemma earlier_prefix_tie_rejects_late_suffix:~LexGe[101;97;97;97;97;101]1 5 0.
Proof.
 intros[Hweak Htie];assert(Hcommon:forall j,0<=j<Z.min(Zlength[101;97;97;97;97;101]-5)(Zlength[101;97;97;97;97;101]-0)->
  Znth(5+j)[101;97;97;97;97;101]0=Znth(0+j)[101;97;97;97;97;101]0).
 { change(forall j,0<=j<1->Znth(5+j)[101;97;97;97;97;101]0=Znth(0+j)[101;97;97;97;97;101]0).
   intros j Hj;assert(j=0)by lia;subst j;reflexivity. }
 pose proof(Htie Hcommon);lia.
Qed.
Lemma rejects_unresolved_earlier_scan_exit:~Scan[101;97;97;97;97;101]1 6 4 5 1 1.
Proof.
 intros Hscan;pose proof(scan_resolves_earlier_suffixes _ _ _ _ _ _ _ Hscan 0 ltac:(unfold Cut,Idx;cbn;lia))as Hlex.
 change(LexGe[101;97;97;97;97;101]1 5 0)in Hlex;apply earlier_prefix_tie_rejects_late_suffix;exact Hlex.
Qed.
Print Assumptions scan_resolves_earlier_suffixes.
Print Assumptions earlier_prefix_tie_rejects_late_suffix.
Print Assumptions rejects_unresolved_earlier_scan_exit.
