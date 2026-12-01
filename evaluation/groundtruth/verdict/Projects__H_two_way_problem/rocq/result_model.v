(* Derive the supplied first-occurrence postcondition from the search invariant. *)
From PVbench.Projects.H_two_way_problem.rocq Require Export string_model.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.
Lemma no_earlier_and_no_room hay needle off:
 NoEarlier hay needle off->Zlength hay<off+Zlength needle->forall index,~substring_at hay needle index.
Proof.
 intros Hbefore Hroom index Hmatch;destruct(Z_lt_dec index off)as[Hlt|Hge].
 - apply(Hbefore index);[destruct(substring_requires_room hay needle index Hmatch);lia|exact Hmatch].
 - destruct(substring_requires_room hay needle index Hmatch);lia.
Qed.
Lemma comparison_ranges_complete hay needle off cut memory k len:
 k<=memory->EqRange hay needle off 0 memory->EqRange hay needle off(Max2 cut memory)len->
 EqRange hay needle off k cut->EqRange hay needle off 0 len.
Proof.
 intros Hk Hprefix Hright Hleft index Hindex.
 destruct(Z_lt_dec index memory)as[Hin|Hnot];[apply Hprefix;lia|].
 destruct(Z_lt_dec index cut)as[Hin|Hnotcut];[apply Hleft;lia|].
 apply Hright;split;[unfold Max2;apply Z.max_lub;lia|lia].
Qed.
Lemma complete_range_is_substring hay needle off:
 0<=off->off+Zlength needle<=Zlength hay->EqRange hay needle off 0(Zlength needle)->substring_at hay needle off.
Proof.
 intros Hoff Hroom Hrange;pose proof(Zlength_nonneg needle)as Hlength;split;[exact Hoff|];split;[exact Hroom|].
 apply nth_ext with(d:=0)(d':=0).
 - apply Nat2Z.inj;rewrite <-!Zlength_correct;rewrite Zlength_sublist by lia;lia.
 - intros index Hindex.
   assert(Hi:0<=Z.of_nat index<Zlength needle).
   { apply Nat2Z.inj_lt in Hindex;rewrite <-Zlength_correct in Hindex;rewrite Zlength_sublist in Hindex by lia;lia. }
   assert(Hlookup:Znth(Z.of_nat index)(sublist off(off+Zlength needle)hay)0=Znth(Z.of_nat index)needle 0).
   { rewrite Znth_sublist by lia;replace(Z.of_nat index+off)with(off+Z.of_nat index)by lia;symmetry;apply Hrange;exact Hi. }
   unfold Znth in Hlookup;rewrite Nat2Z.id in Hlookup;exact Hlookup.
Qed.
Lemma no_earlier_identifies_first hay needle off:
 NoEarlier hay needle off->substring_at hay needle off->first_substring hay needle off.
Proof.
 intros Hbefore Hmatch;unfold first_substring,min_value_of_subset;exists off;split;[|reflexivity].
 unfold min_object_of_subset;split;[exact Hmatch|].
 intros index Hindex;destruct(Z_lt_dec index off)as[Hlt|Hge];[|lia].
 exfalso;apply(Hbefore index);[destruct(substring_requires_room hay needle index Hindex);lia|exact Hindex].
Qed.
Lemma matching_result_from_first hay needle base off:
 first_substring hay needle off->strstr_result hay needle base(base+off).
Proof. intros Hfirst;right;exists off;split;[exact Hfirst|reflexivity]. Qed.
Print Assumptions no_earlier_and_no_room.
Print Assumptions comparison_ranges_complete.
Print Assumptions complete_range_is_substring.
Print Assumptions no_earlier_identifies_first.
Print Assumptions matching_result_from_first.
