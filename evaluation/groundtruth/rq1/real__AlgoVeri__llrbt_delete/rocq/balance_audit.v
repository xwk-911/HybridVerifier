Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import spec_lib math_audit.
Local Open Scope Z_scope.

(* Strict recursive invariant. Almost permits only a red root with a red left
   child; the parent's fixup repairs this temporary insertion state. *)
Inductive Balanced:Tree->nat->Prop:=
 |BalancedEmpty:Balanced Empty 1
 |BalancedBlack:forall i k l r h,Balanced l h->Balanced r h->Color r=0->
   Balanced(Node i k 0 l r)(S h)
 |BalancedRed:forall i k l r h,Balanced l h->Balanced r h->Color l=0->Color r=0->
   Balanced(Node i k 1 l r)h.
Inductive Almost:Tree->nat->Prop:=
 |AlmostBalanced:forall t h,Balanced t h->Almost t h
 |AlmostRed:forall i k l r h,Balanced l h->Balanced r h->Color r=0->
   Almost(Node i k 1 l r)h.

Lemma balanced_color:forall t h,Balanced t h->Color t=0\/Color t=1.
Proof. intros t h H;destruct H;cbn[Color];auto. Qed.
Lemma balanced_height_positive:forall t h,Balanced t h->(0<h)%nat.
Proof. intros t h H;induction H;lia. Qed.
Lemma red_shape:forall t h,Balanced t h->Color t=1->
 exists i k l r,t=Node i k 1 l r/\Balanced l h/\Balanced r h/\Color l=0/\Color r=0.
Proof.
 intros t h H;destruct H;cbn[Color];intros Hc;try discriminate.
 do 4 eexists;repeat split;eauto.
Qed.
Lemma red_left_black:forall t h,Balanced t h->Color t=1->Color(Left t)=0.
Proof. intros t h H Hc;destruct(red_shape t h H Hc)as[i[k[l[r[Heq[Hl[Hr[Hlc Hrc]]]]]]]];subst;exact Hlc. Qed.
Lemma isred_black:forall t,Color t=0->IsRed t=false.
Proof. intros t H;unfold IsRed;rewrite H;reflexivity. Qed.
Lemma isred_red:forall t,Color t=1->IsRed t=true.
Proof. intros t H;unfold IsRed;rewrite H;reflexivity. Qed.
Lemma balanced_recolor_red:forall t h,Balanced t h->Color t=1->Balanced(Blacken t)(S h).
Proof.
 intros t h H Hc;destruct(red_shape t h H Hc)as[i[k[l[r[Heq[Hl[Hr[Hlc Hrc]]]]]]]];subst.
 unfold Blacken;cbn[SetColor];constructor;assumption.
Qed.
Lemma isred_node_black:forall i k l r,IsRed(Node i k 0 l r)=false.
Proof. reflexivity. Qed.
Lemma isred_node_red:forall i k l r,IsRed(Node i k 1 l r)=true.
Proof. reflexivity. Qed.
Ltac color_steps:=repeat first[
 progress cbn[Left Right andb negb RotateLeft RotateRight FlipColors]
 |rewrite isred_node_black|rewrite isred_node_red
 |match goal with
  |H:Color ?t=0|-context[IsRed ?t]=>rewrite(isred_black t H)
  |H:Color ?t=1|-context[IsRed ?t]=>rewrite(isred_red t H)
  end].
Lemma fixup_black_normal:forall i k l r h,Balanced l h->Balanced r h->
 Balanced(Fixup(Node i k 0 l r))(S h).
Proof.
 intros i k l r h Hl Hr.
 destruct(balanced_color l h Hl)as[Hlc|Hlc];destruct(balanced_color r h Hr)as[Hrc|Hrc].
 - unfold Fixup;color_steps;apply BalancedBlack;assumption.
 - destruct(red_shape r h Hr Hrc)as[j[v[a[b[Heq[Ha[Hb[Hac Hbc]]]]]]]];subst r.
   unfold Fixup;color_steps.
   apply BalancedBlack;[apply BalancedRed| |];assumption.
 - pose proof(red_left_black l h Hl Hlc)as Hll.
   unfold Fixup;color_steps;apply BalancedBlack;assumption.
 - destruct(red_shape l h Hl Hlc)as[j[v[a[b[Heql[Ha[Hb[Hac Hbc]]]]]]]].
   destruct(red_shape r h Hr Hrc)as[q[w[c[d[Heqr[Hc[Hd[Hcc Hdc]]]]]]]];subst l r.
   unfold Fixup;color_steps.
   apply BalancedRed;try reflexivity;apply BalancedBlack;assumption.
Qed.
Lemma fixup_black_almost_left:forall i k l r h,Almost l h->Balanced r h->Color r=0->
 Balanced(Fixup(Node i k 0 l r))(S h).
Proof.
 intros i k l r h Hl Hr Hrc;destruct Hl as[l h Hl|j v a b h Ha Hb Hbc].
 - apply fixup_black_normal;assumption.
 - destruct(balanced_color a h Ha)as[Hac|Hac].
   + apply fixup_black_normal;[apply BalancedRed|];assumption.
   + destruct(red_shape a h Ha Hac)as[q[w[c[d[Heq[Hc[Hd[Hcc Hdc]]]]]]]];subst a.
     unfold Fixup;color_steps.
     apply BalancedRed;try reflexivity;apply BalancedBlack;assumption.
Qed.
Lemma fixup_red_left:forall i k l r h,Balanced l h->Balanced r h->Color r=0->
 Almost(Fixup(Node i k 1 l r))h/\Color(Fixup(Node i k 1 l r))=1.
Proof.
 intros i k l r h Hl Hr Hrc.
 destruct(balanced_color l h Hl)as[Hlc|Hlc].
 - unfold Fixup;color_steps;split;[apply AlmostRed;assumption|reflexivity].
 - pose proof(red_left_black l h Hl Hlc)as Hll.
   unfold Fixup;color_steps;split;[apply AlmostRed;assumption|reflexivity].
Qed.
Lemma fixup_red_right:forall i k l r h,Balanced l h->Balanced r h->Color l=0->
 Almost(Fixup(Node i k 1 l r))h/\Color(Fixup(Node i k 1 l r))=1.
Proof.
 intros i k l r h Hl Hr Hlc.
 destruct(balanced_color r h Hr)as[Hrc|Hrc].
 - unfold Fixup;color_steps;split;[apply AlmostRed;assumption|reflexivity].
 - destruct(red_shape r h Hr Hrc)as[j[v[a[b[Heq[Ha[Hb[Hac Hbc]]]]]]]];subst r.
   unfold Fixup;color_steps;split;[|reflexivity].
   apply AlmostRed;[apply BalancedRed| |];assumption.
Qed.
Lemma insert_balanced_state:forall t h,Balanced t h->forall x fresh,
 Almost(Insert t x fresh)h/\
 (Color t=0->Balanced(Insert t x fresh)h)/\
 (Color t=1->Color(Insert t x fresh)=1).
Proof.
 intros t h H;induction H as[|i k l r h Hl IHl Hr IHr Hrc|i k l r h Hl IHl Hr IHr Hlc Hrc];intros x fresh.
 - cbn[Insert Color].
   assert(Balanced(Node fresh x 1 Empty Empty)1)as Hb by(repeat constructor).
   split;[apply AlmostBalanced;exact Hb|split;[intros;exact Hb|discriminate]].
 - cbn[Insert Color].
   destruct(IHl x fresh)as[Al[Bl Cl]];destruct(IHr x fresh)as[Ar[Br Cr]].
   assert(Hb:Balanced(Fixup(if Z.ltb x k then Node i k 0(Insert l x fresh)r
     else if Z.ltb k x then Node i k 0 l(Insert r x fresh)else Node i k 0 l r))(S h)).
   { destruct(Z.ltb x k).
     - apply fixup_black_almost_left;assumption.
     - destruct(Z.ltb k x);apply fixup_black_normal;auto. }
   split;[apply AlmostBalanced;exact Hb|split;[intros;exact Hb|discriminate]].
 - cbn[Insert Color].
   destruct(IHl x fresh)as[Al[Bl Cl]];destruct(IHr x fresh)as[Ar[Br Cr]].
   specialize(Bl Hlc);specialize(Br Hrc).
   assert(Ha:Almost(Fixup(if Z.ltb x k then Node i k 1(Insert l x fresh)r
     else if Z.ltb k x then Node i k 1 l(Insert r x fresh)else Node i k 1 l r))h/\
    Color(Fixup(if Z.ltb x k then Node i k 1(Insert l x fresh)r
     else if Z.ltb k x then Node i k 1 l(Insert r x fresh)else Node i k 1 l r))=1).
   { destruct(Z.ltb x k).
     - apply fixup_red_left;assumption.
     - destruct(Z.ltb k x);[apply fixup_red_right|apply fixup_red_left];assumption. }
   destruct Ha as[Ha Hcolor];split;[exact Ha|split;[discriminate|intros;exact Hcolor]].
Qed.
Lemma balanced_colors_valid:forall t h,Balanced t h->ColorsValid t.
Proof. intros t h H;induction H;cbn[ColorsValid];tauto. Qed.
Lemma balanced_red_left_rule:forall t h,Balanced t h->IsRed t=true->IsRed(Left t)=false.
Proof.
 intros t h H Hred;destruct(balanced_color t h H)as[Hc|Hc].
 - rewrite(isred_black t Hc)in Hred;discriminate.
 - apply isred_black;apply(red_left_black t h H Hc).
Qed.
Lemma balanced_red_rules:forall t h,Balanced t h->RedRules t.
Proof.
 intros t h H;induction H;cbn[RedRules];[exact I| |];
 repeat split;try assumption;[apply isred_black;assumption|eapply balanced_red_left_rule;eauto|
 apply isred_black;assumption|eapply balanced_red_left_rule;eauto].
Qed.
Lemma balanced_black_height:forall t h,Balanced t h->BlackHeight t=Some h.
Proof.
 intros t h H;induction H;cbn[BlackHeight];[reflexivity| |];
 rewrite IHBalanced1,IHBalanced2,Nat.eqb_refl;reflexivity.
Qed.
Lemma balanced_llrbt:forall t h,Balanced t h->Ordered t->LLRBT t.
Proof.
 intros t h H Ho;unfold LLRBT;split;[exact Ho|split;[eapply balanced_colors_valid;eauto|]].
 split;[eapply balanced_red_rules;eauto|exists h;eapply balanced_black_height;eauto].
Qed.
Lemma almost_llrbt:forall t h,Almost t h->Ordered t->LLRBT t.
Proof.
 intros t h H;destruct H as[t h H|i k l r h Hl Hr Hrc];intros Ho.
 - eapply balanced_llrbt;eauto.
 - unfold LLRBT;split;[exact Ho|split].
   + cbn[ColorsValid];split;[auto|split;eapply balanced_colors_valid;eauto].
   + split.
     * cbn[RedRules];split;[eapply balanced_red_rules;eauto|split;[eapply balanced_red_rules;eauto|]].
       split;[apply isred_black;assumption|eapply balanced_red_left_rule;eauto].
     * exists h;cbn[BlackHeight];rewrite(balanced_black_height l h Hl),(balanced_black_height r h Hr),Nat.eqb_refl;reflexivity.
Qed.
Lemma blacken_almost:forall t h,Almost t h->exists final_height,
 Balanced(Blacken t)final_height/\Color(Blacken t)=0.
Proof.
 intros t h H;destruct H as[t h H|i k l r h Hl Hr Hrc].
 - destruct H as[|i k l r h Hl Hr Hrc|i k l r h Hl Hr Hlc Hrc];unfold Blacken;cbn[SetColor Color].
   + exists 1%nat;split;[constructor|reflexivity].
   + exists(S h);split;[apply BalancedBlack;assumption|reflexivity].
   + exists(S h);split;[apply BalancedBlack;assumption|reflexivity].
 - unfold Blacken;cbn[SetColor Color];exists(S h);split;[apply BalancedBlack;assumption|reflexivity].
Qed.
Lemma build_balanced:forall keys,exists h,Balanced(Build keys)h/\Color(Build keys)=0.
Proof.
 assert(H:forall keys t h,Balanced t h->Color t=0->exists final_height,
  Balanced(fold_left BuildStep keys t)final_height/\Color(fold_left BuildStep keys t)=0).
 { induction keys as[|x tail IH];intros t h Hb Hc;cbn[fold_left].
   - exists h;split;assumption.
   - destruct(insert_balanced_state t h Hb x(Z.of_nat(Size t)))as[Ha _].
     destruct(blacken_almost _ _ Ha)as[hnext[Hnext Cnext]].
     unfold BuildStep;eapply IH;eauto. }
 intros keys;unfold Build;eapply H;[constructor|reflexivity].
Qed.
Lemma build_llrbt:forall keys,LLRBT(Build keys)/\Color(Build keys)=0.
Proof.
 intros keys;destruct(build_balanced keys)as[h[Hb Hc]];split;[eapply balanced_llrbt;eauto using build_ordered|exact Hc].
Qed.
Lemma insert_result_balanced:forall t h x fresh,Balanced t h->Ordered t->InsertResult t(Insert t x fresh)x.
Proof.
 intros t h x fresh Hb Ho;unfold InsertResult;split.
 - destruct(insert_balanced_state t h Hb x fresh)as[Ha _];eapply almost_llrbt;[exact Ha|apply insert_ordered;exact Ho].
 - apply insert_membership.
Qed.
Lemma array_client_insert_result:forall keys x,
 InsertResult(Build keys)(Blacken(Insert(Build keys)x(Z.of_nat(Size(Build keys)))))x/\
 Color(Blacken(Insert(Build keys)x(Z.of_nat(Size(Build keys)))))=0.
Proof.
 intros keys x;destruct(build_balanced keys)as[h[Hb Hc]].
 destruct(insert_balanced_state(Build keys)h Hb x(Z.of_nat(Size(Build keys))))as[Ha _].
 destruct(blacken_almost _ _ Ha)as[final_height[Hfinal Cfinal]].
 split;[unfold InsertResult;split|exact Cfinal].
 - eapply balanced_llrbt;[exact Hfinal|unfold Blacken;apply set_color_ordered;apply insert_ordered;apply build_ordered].
 - intros q;unfold Blacken;rewrite set_color_elements;apply insert_membership.
Qed.
Print Assumptions balanced_colors_valid.
Print Assumptions balanced_red_left_rule.
Print Assumptions balanced_red_rules.
Print Assumptions balanced_black_height.
Print Assumptions balanced_llrbt.
Print Assumptions almost_llrbt.
Print Assumptions blacken_almost.
Print Assumptions build_balanced.
Print Assumptions build_llrbt.
Print Assumptions insert_result_balanced.
Print Assumptions array_client_insert_result.
Print Assumptions fixup_black_almost_left.
Print Assumptions fixup_red_left.
Print Assumptions fixup_red_right.
Print Assumptions insert_balanced_state.
Print Assumptions isred_node_black.
Print Assumptions isred_node_red.

Print Assumptions balanced_color.
Print Assumptions balanced_height_positive.
Print Assumptions red_shape.
Print Assumptions red_left_black.
Print Assumptions isred_black.
Print Assumptions isred_red.
Print Assumptions balanced_recolor_red.
Print Assumptions fixup_black_normal.
