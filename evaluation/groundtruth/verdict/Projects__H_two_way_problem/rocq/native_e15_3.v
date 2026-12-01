From PVbench.Projects.H_two_way_problem.rocq Require Import plan_support.
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.
Local Opaque UCharArray.full UCharArray.missing_i UIntArray.full UIntArray.missing_i.
Lemma proof_of_twoway_strstr_entail_wit_15_3:twoway_strstr_entail_wit_15_3.
Proof. unfold twoway_strstr_entail_wit_15_3;right;intros;
 change(sizeof(UCHAR))with 1 in*;repeat rewrite Z.mul_1_r in*;
 assert(Hoff:off_2=p)by lia;subst off_2;
 rewrite PreH20 in PreH5;
 rewrite !sublist_split_app_l in PreH5 by lia;
 pose proof(periodic_plan ns ms p PreH15 PreH5)as Hplan;rewrite <-PreH12 in Hplan;
 pose proof(no_earlier_initial hs ns)as Hearlier;
 pose proof(eq_range_empty hs ns 0 0)as Heq;
 assert(Hmem:Memory 0(l-p))by(left;reflexivity);
 pose proof PreH14 as Hb;destruct Hb as[Hbs[Hsh Hrest]];
 Exists 0 0;repeat rewrite Z.mul_0_l;repeat rewrite Z.mul_0_r;repeat rewrite Z.add_0_r;repeat rewrite Z.sub_0_r;
 sep_apply(haystack_cursor_initial h_pre hs);two_way_entailer;try assumption;lia. Qed.
Print Assumptions proof_of_twoway_strstr_entail_wit_15_3.
