From PVbench.Projects.H_two_way_problem.rocq Require Import plan_support.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_15_2:twoway_strstr_entail_wit_15_2.
Proof. unfold twoway_strstr_entail_wit_15_2;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 assert(Hoff:off_2=p)by lia;subst off_2;
 rewrite PreH21 in PreH6;rewrite !sublist_split_app_l in PreH6 by lia;
 pose proof(candidate_bounds ns ms p PreH16)as[Hms[Hcutbounds Hp]];
 assert(Hcutpos:0<Cut ms).
 { destruct(Z.eq_dec(Cut ms)0)as[Hzero|Hnonzero];[|lia].
    exfalso;apply PreH6;rewrite Hzero;rewrite Z.add_0_r;rewrite !Zsublist_nil by lia;reflexivity. }
 assert(Hidx:Idx ms=ms).
 { unfold Idx;destruct(Z.eqb_spec ms 4294967295)as[Heq|Hneq];[|reflexivity].
    subst ms;change(Cut 4294967295)with 0 in Hcutpos;lia. }
 assert(Hcut:Cut ms=ms+1)by(unfold Cut;rewrite Hidx;reflexivity);
 assert(Hdiff:unsigned_last_nbits(l-ms)32=l-ms).
 { unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 assert(Hdiff1:unsigned_last_nbits(unsigned_last_nbits(l-ms)32-1)32=l-ms-1).
 { rewrite Hdiff;unfold unsigned_last_nbits;change(2^32)with 4294967296;rewrite Z.mod_small by lia;reflexivity. }
 rewrite Hdiff1 in PreH1;
 pose proof(nonperiodic_plan ns ms p PreH16 PreH6)as Hplan;
 rewrite Hidx,<-PreH13 in Hplan;
rewrite Z.max_r in Hplan by lia;
 replace(l-ms-1+1)with(l-ms)in Hplan by lia;
 assert(Hresultwrap:unsigned_last_nbits(unsigned_last_nbits(unsigned_last_nbits(l-ms)32-1)32+1)32=l-ms).
 { rewrite Hdiff1;replace(l-ms-1+1)with(l-ms)by lia;exact Hdiff. }
 rewrite Hresultwrap;
pose proof(no_earlier_initial hs ns)as Hearlier;
 pose proof(eq_range_empty hs ns 0 0)as Heq;
 assert(Hmem:Memory 0 0)by(left;reflexivity);
 pose proof PreH15 as Hb;destruct Hb as[Hbs[Hsh Hrest]];
 Exists 0 0;repeat rewrite Z.mul_0_l;repeat rewrite Z.mul_0_r;repeat rewrite Z.add_0_r;repeat rewrite Z.sub_0_r;
 sep_apply(haystack_cursor_initial h_pre hs);two_way_entailer;try assumption;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_15_2.
