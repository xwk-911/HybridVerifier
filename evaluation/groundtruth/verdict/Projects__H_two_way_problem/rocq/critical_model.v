(* A maximal suffix cannot have equal nonempty blocks across its cut. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support factor_model skip_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma maximal_suffix_no_boundary_square word direction cut delta:
 direction<>0->0<=cut<Zlength word->0<delta<=cut->cut+delta<=Zlength word->
 (forall other,0<=other<Zlength word->LexGe word direction cut other)->
 (forall j,0<=j<delta->Znth(cut+j)word 0=Znth(cut-delta+j)word 0)->False.
Proof.
 intros Hdir Hcut Hdelta Hroom Hmax Hboundary.
 destruct(Hmax(cut-delta)ltac:(lia))as[Hbefore Htie].
 assert(Hall:forall index,0<=index->0<=index<Zlength word-cut->
   Znth(cut+index)word 0=Znth(cut-delta+index)word 0).
 { refine(Z_lt_induction(fun index=>0<=index<Zlength word-cut->Znth(cut+index)word 0=Znth(cut-delta+index)word 0)_);intros index IH Hindex.
   destruct(Z_lt_ge_dec index delta)as[Hsmall|Hlarge].
   - apply Hboundary;lia.
   - assert(Hge:direction*Znth(cut+index)word 0>=direction*Znth(cut-delta+index)word 0).
     { apply Hbefore;[lia|];intros j Hj;apply IH;lia. }
     destruct(Hmax(cut+delta)ltac:(lia))as[Hafter Haftertie].
     assert(Hle:direction*Znth(cut+(index-delta))word 0>=direction*Znth(cut+delta+(index-delta))word 0).
     { apply Hafter;[lia|];intros j Hj.
       pose proof(IH(j+delta)ltac:(lia)ltac:(lia))as Heq.
       replace(cut+(j+delta))with(cut+delta+j)in Heq by lia.
       replace(cut-delta+(j+delta))with(cut+j)in Heq by lia;symmetry;exact Heq. }
     replace(cut+(index-delta))with(cut-delta+index)in Hle by lia.
     replace(cut+delta+(index-delta))with(cut+index)in Hle by lia;nia. }
 assert(Hprefix:forall j,0<=j<Z.min(Zlength word-cut)(Zlength word-(cut-delta))->
   Znth(cut+j)word 0=Znth(cut-delta+j)word 0).
 { intros j Hj;apply Hall;[lia|];pose proof(Z.le_min_l(Zlength word-cut)(Zlength word-(cut-delta)));lia. }
 specialize(Htie Hprefix);lia.
Qed.
Print Assumptions maximal_suffix_no_boundary_square.
Lemma right_mismatch_jump hay needle off cut forward backward limit:
 0<=off->0<=cut<=limit->limit<Zlength needle->
 0<=forward<=cut->0<=backward<=cut->
 (forall other,0<=other<Zlength needle->LexGe needle 1 forward other)->
 (forall other,0<=other<Zlength needle->LexGe needle (-1) backward other)->
 (forall delta,0<delta<=cut->cut+delta<=Zlength needle->
  (forall j,0<=j<delta->Znth(cut+j)needle 0=Znth(cut-delta+j)needle 0)->False)->
 NoEarlier hay needle off->EqRange hay needle off cut limit->
 Znth limit needle 0<>Znth(off+limit)hay 0->
 NoEarlier hay needle(off+(limit-cut+1)).
Proof.
 intros Hoff Hcut Hlimit Hforward Hbackward Hmaxforward Hmaxbackward Hnosquare Hearlier Hrange Hmismatch candidate Hcandidate Hmatch.
 destruct(Z_lt_ge_dec candidate off)as[Hbefore|Hafter];[apply(Hearlier candidate ltac:(lia));exact Hmatch|].
 set(delta:=candidate-off).
 assert(Hdelta:0<=delta<=limit-cut)by(unfold delta;lia).
 destruct(Z.eq_dec delta 0)as[Hzero|Hpositive].
 - assert(Hpoint:=substring_point hay needle candidate limit Hmatch ltac:(lia)).
   replace(candidate+limit)with(off+limit)in Hpoint by(unfold delta in*;lia);contradiction.
 - destruct(Z_le_dec delta cut)as[Hsmall|Hlarge].
   + apply(Hnosquare delta ltac:(lia)ltac:(lia));intros j Hj.
     pose proof(Hrange(cut+j)ltac:(lia))as Hcurrent.
     pose proof(substring_point hay needle candidate(cut-delta+j)Hmatch ltac:(lia))as Hnext.
     replace(candidate+(cut-delta+j))with(off+(cut+j))in Hnext by(unfold delta in*;lia);congruence.
   + assert(Hineq:forall direction start,
      0<=start<=cut->
      (forall other,0<=other<Zlength needle->LexGe needle direction start other)->
      direction*Znth(limit-delta)needle 0>=direction*Znth limit needle 0).
     { intros direction start Hstart Hmax.
       destruct(Hmax(start+delta)ltac:(lia))as[Hweak Htie].
       specialize(Hweak(limit-delta-start)).
       replace(start+(limit-delta-start))with(limit-delta)in Hweak by lia.
       replace(start+delta+(limit-delta-start))with limit in Hweak by lia.
       apply Hweak;[lia|];intros j Hj.
       pose proof(substring_point hay needle candidate(start+j)Hmatch ltac:(lia))as Hnext.
       pose proof(Hrange(start+delta+j)ltac:(lia))as Hcurrent.
       replace(candidate+(start+j))with(off+(start+delta+j))in Hnext by(unfold delta;lia);congruence. }
     pose proof(Hineq 1 forward Hforward Hmaxforward)as Hge.
     pose proof(Hineq(-1)backward Hbackward Hmaxbackward)as Hle.
     pose proof(substring_point hay needle candidate(limit-delta)Hmatch ltac:(lia))as Hnext.
     replace(candidate+(limit-delta))with(off+limit)in Hnext by(unfold delta;lia);lia.
Qed.
Print Assumptions right_mismatch_jump.
Lemma matched_right_range hay needle off cut memory limit:
 0<=cut->EqRange hay needle off 0 memory->EqRange hay needle off(Max2 cut memory)limit->
 EqRange hay needle off cut limit.
Proof.
 intros Hcut Hprefix Hright index Hindex;destruct(Z_lt_ge_dec index memory)as[Hbefore|Hafter].
 - apply Hprefix;lia.
 - apply Hright;unfold Max2;split;[apply Z.max_lub;lia|lia].
Qed.
Print Assumptions matched_right_range.
Lemma candidate_right_mismatch hay needle off ms period limit:
 Candidate needle ms period->0<=off->Cut ms<=limit->limit<Zlength needle->
 NoEarlier hay needle off->EqRange hay needle off(Cut ms)limit->
 Znth limit needle 0<>Znth(off+limit)hay 0->
 NoEarlier hay needle(off+(limit-Cut ms+1)).
Proof.
 intros Hcandidate Hoff Hcut Hlimit Hearlier Hrange Hmismatch.
 destruct Hcandidate as[i[j[pi[pj[Hi[Hj Hchoice]]]]]].
 pose proof Hi as HiFacts;destruct HiFacts as[Hirange[Hicut[Hpi[Hperiodi[Hmini Hilex]]]]].
 pose proof Hj as HjFacts;destruct HjFacts as[Hjrange[Hjcut[Hpj[Hperiodj[Hminj Hjlex]]]]].
 destruct Hchoice as[[Hgt[Hms Hp]]|[Hle[Hms Hp]]];subst ms;subst period.
 - eapply right_mismatch_jump with(forward:=Cut i)(backward:=Cut j);try eassumption;try lia.
   intros delta Hdelta Hroom Hsquare.
   eapply(maximal_suffix_no_boundary_square needle(-1)(Cut j)delta);try eassumption;lia.
 - eapply right_mismatch_jump with(forward:=Cut i)(backward:=Cut j);try eassumption;try lia.
   intros delta Hdelta Hroom Hsquare.
   eapply(maximal_suffix_no_boundary_square needle 1(Cut i)delta);try eassumption;lia.
Qed.
Lemma encoded_index_difference ip limit:
 0<=ip<=4294967295->0<=limit<4294967295->Cut ip<=limit->
 unsigned_last_nbits(limit-ip)32=limit-Idx ip.
Proof.
 intros Hip Hlimit Hcut;unfold Cut,Idx in*;unfold unsigned_last_nbits;change(2^32)with 4294967296.
 destruct(Z.eqb_spec ip 4294967295)as[Heq|Hne].
 - subst ip;replace(limit-4294967295)with((limit+1)+(-1)*4294967296)by lia.
   rewrite Z.mod_add by lia;rewrite Z.mod_small by lia;lia.
 - rewrite Z.mod_small by lia;reflexivity.
Qed.
Print Assumptions candidate_right_mismatch.
Print Assumptions encoded_index_difference.
