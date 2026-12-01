Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export delete_sizes.
Import ListNotations.
Local Open Scope Z_scope.
Lemma delete_min_functional fuel:forall t h,(Size t<fuel)%nat->Ordered t->Deletable t h->
 Ordered(DeleteMinFuel fuel t)/\(forall q,In q(Elements(DeleteMinFuel fuel t))<->In q(Elements t)/\q<>Value(MinNode t)).
Proof.
 induction fuel as[|fuel IH];intros t h Hfuel Hord Hready;[lia|].
 destruct t as[|i k c l r].
 - cbn[DeleteMinFuel Ordered Elements];split;[exact I|intros q;cbn;tauto].
 - destruct l as[|li lk lc a b].
   + assert(Hr:r=Empty)by(exact(balanced_no_left_is_leaf(Node i k c Empty r)h(proj1 Hready)eq_refl));subst r.
     cbn[DeleteMinFuel Ordered Elements MinNode Value];split;[exact I|intros q;cbn;intuition congruence].
   + rewrite delete_min_unroll by reflexivity.
     set(original:=Node i k c(Node li lk lc a b)r)in *.
     pose proof(left_state_prepare _ _ Hready eq_refl)as Hstate.
     destruct(left_state_child _ _ _ Hstate)as[Hchild Hnon].
     assert(Hbound:(Size(Left(ShiftLeft original))<fuel)%nat).
     { pose proof(left_size_lt _ Hnon)as Hsz;rewrite shift_left_size in Hsz;lia. }
     assert(Hordshift:Ordered(ShiftLeft original))by(apply shift_left_ordered;exact Hord).
     assert(Hleft:Nonempty(Left(ShiftLeft original))=true)by(apply shift_left_keeps_left;reflexivity).
     assert(Hmin:Value(MinNode(Left(ShiftLeft original)))=Value(MinNode original)).
     { rewrite<-(min_node_left _ Hleft).
       apply min_value_same_elements;try assumption;[reflexivity|apply shift_left_elements]. }
     destruct(IH _ _ Hbound(ordered_left _ Hordshift)Hchild)as[Hnew Hmem].
     destruct(ShiftLeft original)as[|j v col l' r']eqn:Hshift;[discriminate|].
     cbn[Left Right]in *;cbn[Ordered]in Hordshift;destruct Hordshift as[Hl[Hr[Hlv Hvr]]].
     assert(Hminlt:Value(MinNode l')<v).
     { rewrite Forall_forall in Hlv;apply Hlv;apply min_node_in;exact Hleft. }
     assert(Hright:forall q,In q(Elements r')->Value(MinNode l')<q).
     { intros q Hq;rewrite Forall_forall in Hvr;specialize(Hvr q Hq);lia. }
     split.
     * apply fixup_ordered;cbn[WithLeft Ordered];split;[exact Hnew|split;[exact Hr|split;[|exact Hvr]]].
       eapply forall_subset;[exact Hlv|intros q Hq;apply(proj1(Hmem q))in Hq;tauto].
     * intros q;rewrite fixup_elements;cbn[WithLeft Elements].
       assert(Heq:Elements original=Elements l'++v::Elements r').
       { pose proof(shift_left_elements original)as H;rewrite Hshift in H;exact(eq_sym H). }
       rewrite Heq,!in_app_iff;cbn[In];rewrite Hmem,<-Hmin.
       specialize(Hright q);intuition lia.
Qed.
Lemma left_prune_functional t x l':Ordered t->x<Value t->Ordered l'->
 (forall q,In q(Elements l')<->In q(Elements(Left t))/\q<>x)->
 Ordered(Fixup(WithLeft t l'))/\(forall q,In q(Elements(Fixup(WithLeft t l')))<->In q(Elements t)/\q<>x).
Proof.
 intros Hord Hx Hnew Hmem;destruct t as[|i k c l r].
 - cbn[WithLeft Fixup Ordered Elements];split;[exact I|intros;cbn;tauto].
 - cbn[Ordered]in Hord;destruct Hord as[Hl[Hr[Hlk Hkr]]];cbn[Value]in Hx;cbn[Left]in Hmem.
   split.
   + apply fixup_ordered;cbn[WithLeft Ordered];split;[exact Hnew|split;[exact Hr|split;[|exact Hkr]]].
     eapply forall_subset;[exact Hlk|intros q Hq;apply(proj1(Hmem q))in Hq;tauto].
   + intros q;rewrite fixup_elements;cbn[WithLeft Elements];rewrite !in_app_iff;cbn[In];rewrite Hmem.
     assert(Hright:In q(Elements r)->x<q)by(intros Hq;rewrite Forall_forall in Hkr;specialize(Hkr q Hq);lia).
     intuition lia.
Qed.
Lemma right_prune_functional t x r':Ordered t->Value t<x->Ordered r'->
 (forall q,In q(Elements r')<->In q(Elements(Right t))/\q<>x)->
 Ordered(Fixup(WithRight t r'))/\(forall q,In q(Elements(Fixup(WithRight t r')))<->In q(Elements t)/\q<>x).
Proof.
 intros Hord Hx Hnew Hmem;destruct t as[|i k c l r].
 - cbn[WithRight Fixup Ordered Elements];split;[exact I|intros;cbn;tauto].
 - cbn[Ordered]in Hord;destruct Hord as[Hl[Hr[Hlk Hkr]]];cbn[Value]in Hx;cbn[Right]in Hmem.
   split.
   + apply fixup_ordered;cbn[WithRight Ordered];split;[exact Hl|split;[exact Hnew|split;[exact Hlk|]]].
     eapply forall_subset;[exact Hkr|intros q Hq;apply(proj1(Hmem q))in Hq;tauto].
   + intros q;rewrite fixup_elements;cbn[WithRight Elements];rewrite !in_app_iff;cbn[In];rewrite Hmem.
     assert(Hleft:In q(Elements l)->q<x)by(intros Hq;rewrite Forall_forall in Hlk;specialize(Hlk q Hq);lia).
     intuition lia.
Qed.
Lemma replace_min_functional t x r':Ordered t->Nonempty t=true->x=Value t->Nonempty(Right t)=true->Ordered r'->
 (forall q,In q(Elements r')<->In q(Elements(Right t))/\q<>Value(MinNode(Right t)))->
 Ordered(Fixup(WithValue(WithRight t r')(Value(MinNode(Right t)))))/\
 (forall q,In q(Elements(Fixup(WithValue(WithRight t r')(Value(MinNode(Right t))))))<->In q(Elements t)/\q<>x).
Proof.
 intros Hord Hnon Hx Hrn Hnew Hmem;destruct t as[|i k c l r];[discriminate|].
 cbn[Value]in Hx;subst x;cbn[Right]in Hrn,Hmem.
 cbn[Ordered]in Hord;destruct Hord as[Hl[Hr[Hlk Hkr]]].
 pose proof(min_node_in r Hrn)as Hminin.
 pose proof(min_node_lower_bound r Hr Hrn)as Hminlower.
 assert(Hminlt:k<Value(MinNode r))by(rewrite Forall_forall in Hkr;apply Hkr;exact Hminin).
 split.
 - apply fixup_ordered;cbn[WithRight WithValue Right Ordered];split;[exact Hl|split;[exact Hnew|split]].
   + apply Forall_forall;intros q Hq;rewrite Forall_forall in Hlk;specialize(Hlk q Hq);lia.
   + apply Forall_forall;intros q Hq;apply(proj1(Hmem q))in Hq;destruct Hq as[Hq Hneq].
     rewrite Forall_forall in Hminlower;specialize(Hminlower q Hq);lia.
 - intros q;rewrite fixup_elements;cbn[WithRight WithValue Right Elements];rewrite !in_app_iff;cbn[In];rewrite Hmem.
   assert(Hleft:In q(Elements l)->q<k)by(intros Hq;rewrite Forall_forall in Hlk;apply Hlk;exact Hq).
   assert(Hright:In q(Elements r)->k<q)by(intros Hq;rewrite Forall_forall in Hkr;apply Hkr;exact Hq).
   destruct(Z.eq_dec q(Value(MinNode r)))as[Heq|Hneq];[subst q|];intuition lia.
Qed.
Lemma search_turned_leaf_elements t h x:SearchReady t h x->Nonempty t=true->Nonempty(Right(TurnRight t))=false->
 Elements(TurnRight t)=[Value(TurnRight t)].
Proof.
 intros Hready Hnon Hempty.
 destruct(search_turned_no_right _ _ _ Hready Hnon Hempty)as[-> Hc].
 destruct Hready as[[Hb Hdel]|[Hlean Htarget]].
 - destruct(red_shape t 1 Hb Hc)as[i[k[l[r[-> [Hl[Hr[Hlc Hrc]]]]]]]].
   assert(Hl0:l=Empty)by(apply balanced_black_height_one;assumption).
   assert(Hr0:r=Empty)by(apply balanced_black_height_one;assumption).
   subst l r;reflexivity.
 - destruct Hlean as[i[k[l[r[ch[He Hrest]]]]]];rewrite He in Hc;discriminate.
Qed.
Lemma delete_fuel_functional fuel:forall t h x,(Size t<fuel)%nat->Ordered t->SearchReady t h x->
 Ordered(DeleteFuel fuel t x)/\(forall q,In q(Elements(DeleteFuel fuel t x))<->In q(Elements t)/\q<>x).
Proof.
 induction fuel as[|fuel IH];intros t h x Hfuel Hord Hready;[lia|].
 destruct t as[|i k c l r].
 - cbn[DeleteFuel Ordered Elements];split;[exact I|intros;cbn;tauto].
 - set(original:=Node i k c l r)in *.
   change(Ordered(DeleteFuel(S fuel)original x)/\(forall q,In q(Elements(DeleteFuel(S fuel)original x))<->In q(Elements original)/\q<>x)).
   cbn[DeleteFuel Value original];fold original;destruct(Z.ltb x k)eqn:Hlt.
   + apply Z.ltb_lt in Hlt.
     assert(Hstrict:Deletable original h)by(eapply search_left_strict;[exact Hready|exact Hlt]).
     pose proof(left_state_prepare _ _ Hstrict eq_refl)as Hstate.
     destruct(left_state_child _ _ _ Hstate)as[Hchild Hnon].
     assert(Hbound:(Size(Left(ShiftLeft original))<fuel)%nat).
     { pose proof(left_size_lt _ Hnon)as Hsz;rewrite shift_left_size in Hsz;lia. }
     assert(Hordshift:Ordered(ShiftLeft original))by(apply shift_left_ordered;exact Hord).
     assert(Hx:x<Value(ShiftLeft original))by(pose proof(shift_left_value_ge original Hord eq_refl);change(x<Value original)in Hlt;lia).
     destruct(IH _ _ x Hbound(ordered_left _ Hordshift)(or_introl Hchild))as[Hnew Hmem].
     destruct(left_prune_functional _ _ _ Hordshift Hx Hnew Hmem)as[Hout Hmemout].
     rewrite shift_left_elements in Hmemout;split;[exact Hout|exact Hmemout].
   + apply Z.ltb_ge in Hlt.
     pose proof(right_state_prepare _ _ _ Hready eq_refl Hlt)as Hstate.
     destruct(andb(Z.eqb x(Value(TurnRight original)))(negb(Nonempty(Right(TurnRight original)))))eqn:Hearly.
     * apply andb_true_iff in Hearly;destruct Hearly as[Heq Hempty];apply Z.eqb_eq in Heq;apply negb_true_iff in Hempty.
       pose proof(search_turned_leaf_elements _ _ _ Hready eq_refl Hempty)as Hleaf.
       split;[exact I|intros q;change(False<->In q(Elements original)/\q<>x)].
       rewrite<-(turn_right_elements original),Hleaf,<-Heq;cbn;intuition congruence.
     * set(current:=ShiftRight(TurnRight original))in *.
       destruct(right_state_child _ _ _ _ Hstate)as[Hchild Hnon].
       assert(Hbound:(Size(Right current)<fuel)%nat).
       { pose proof(right_size_lt _ Hnon)as Hsz;unfold current in Hsz;rewrite shift_right_size,turn_right_size in Hsz;unfold current;lia. }
       assert(Hordcur:Ordered current)by(unfold current;apply shift_right_ordered;apply turn_right_ordered;exact Hord).
       assert(Hcur:Elements current=Elements original)by(unfold current;rewrite shift_right_elements,turn_right_elements;reflexivity).
       destruct(Z.eqb x(Value current))eqn:Hmatch.
       -- apply Z.eqb_eq in Hmatch.
          assert(Hstrict:Deletable(Right current)(ChildHeight current h))by(eapply ordered_equal_right_strict;eauto).
          destruct(Nonempty(MinNode(Right current)))eqn:Hmin.
          ++ destruct(delete_min_functional fuel _ _ Hbound(ordered_right _ Hordcur)Hstrict)as[Hnew Hmem].
             assert(Hrn:Nonempty(Right current)=true)by(rewrite<-(min_node_nonempty(Right current));exact Hmin).
             destruct(replace_min_functional _ _ _ Hordcur Hnon Hmatch Hrn Hnew Hmem)as[Hout Hmemout].
             rewrite Hcur in Hmemout;split;assumption.
          ++ rewrite min_node_nonempty in Hmin;unfold current in Hmin.
             destruct(shift_right_empty_right _ Hmin)as[Hempty Hid].
             unfold current in Hmatch;rewrite Hid in Hmatch.
             rewrite<-Hmatch,Z.eqb_refl,Hempty in Hearly;discriminate.
       -- apply Z.eqb_neq in Hmatch.
          assert(Hle:Value current<=x).
          { pose proof(turn_right_value_le original Hord eq_refl)as Hturn.
            pose proof(shift_right_value_le _ (turn_right_ordered original Hord)ltac:(rewrite turn_right_nonempty;reflexivity))as Hshift.
            change(Value original<=x)in Hlt;unfold current;lia. }
          assert(Hx:Value current<x)by lia.
          destruct(IH _ _ x Hbound(ordered_right _ Hordcur)Hchild)as[Hnew Hmem].
          destruct(right_prune_functional _ _ _ Hordcur Hx Hnew Hmem)as[Hout Hmemout].
          rewrite Hcur in Hmemout;split;assumption.
Qed.
Lemma delete_functional t h x:Balanced t h->Color t=0->Ordered t->
 Ordered(Delete t x)/\(forall q,In q(Elements(Delete t x))<->In q(Elements t)/\q<>x).
Proof.
 intros Hb Hc Hord;destruct(ready_to_delete_deletable t h Hb Hc)as[ch Hready].
 assert(Hbound:(Size(ReadyToDelete t)<S(Size t))%nat)by(rewrite ready_to_delete_size;lia).
 destruct(delete_fuel_functional(S(Size t))_ ch x Hbound(ready_to_delete_ordered t Hord)(or_introl Hready))as[Ho Hmem].
 unfold Delete,Blacken;split;[apply set_color_ordered;exact Ho|intros q;rewrite set_color_elements,Hmem,ready_to_delete_elements;reflexivity].
Qed.
Lemma delete_final_result keys x:DeleteResult(Build keys)(DeleteFinal keys x)x/\Color(DeleteFinal keys x)=0.
Proof.
 destruct(build_balanced keys)as[h[Hb Hc]].
 destruct(delete_functional _ _ x Hb Hc(build_ordered keys))as[Ho Hmem].
 destruct(delete_final_balanced keys x)as[final_height[Hfinal Cfinal]].
 split;[split|exact Cfinal].
 - eapply balanced_llrbt;[exact Hfinal|exact Ho].
 - exact Hmem.
Qed.
Lemma delete_final_input_membership keys x q:
 In q(Elements(DeleteFinal keys x))<->In q keys/\q<>x.
Proof. destruct(delete_final_result keys x)as[[Hvalid Hmem]Hc];rewrite Hmem,build_membership;reflexivity. Qed.

Print Assumptions delete_min_functional.
Print Assumptions left_prune_functional.
Print Assumptions right_prune_functional.
Print Assumptions replace_min_functional.
Print Assumptions search_turned_leaf_elements.
Print Assumptions delete_fuel_functional.
Print Assumptions delete_functional.
Print Assumptions delete_final_result.
Print Assumptions delete_final_input_membership.
