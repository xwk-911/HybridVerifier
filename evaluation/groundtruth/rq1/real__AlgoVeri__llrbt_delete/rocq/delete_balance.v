Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia Coq.Bool.Bool.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export delete_lemmas.
Local Open Scope Z_scope.
Lemma fixup_black_right_black i k l r h:Balanced l h->Balanced r h->Color r=0->
 Balanced(Fixup(Node i k 0 l r))(S h)/\Color(Fixup(Node i k 0 l r))=0.
Proof.
 intros Hl Hr Hrc;destruct(balanced_color l h Hl)as[Hlc|Hlc].
 - unfold Fixup;color_steps;split;[constructor;assumption|reflexivity].
 - pose proof(red_left_black l h Hl Hlc)as Hll;unfold Fixup;color_steps;split;[constructor;assumption|reflexivity].
Qed.
Lemma fixup_black_left_black i k l r h:Balanced l h->Balanced r h->Color l=0->
 Balanced(Fixup(Node i k 0 l r))(S h)/\Color(Fixup(Node i k 0 l r))=0.
Proof.
 intros Hl Hr Hlc;destruct(balanced_color r h Hr)as[Hrc|Hrc].
 - unfold Fixup;color_steps;split;[constructor;assumption|reflexivity].
 - destruct(red_shape r h Hr Hrc)as[j[v[a[b[Heq[Ha[Hb[Hac Hbc]]]]]]]];subst r.
   unfold Fixup;color_steps;split;[constructor;[constructor| |]|];try assumption;try reflexivity.
Qed.
Lemma fixup_red_black_children i k l r h:Balanced l h->Balanced r h->Color l=0->Color r=0->
 Fixup(Node i k 1 l r)=Node i k 1 l r.
Proof. intros Hl Hr Hlc Hrc;unfold Fixup;color_steps;reflexivity. Qed.

(* The child to be visited is deletable. A black parent may temporarily have
   two red children; the exact common fixup restores its invariant. *)
Definition LeftState(t:Tree)(h:nat)(original_color:Z):Prop:=
 exists i k c l r ch,t=Node i k c l r/\Balanced l ch/\Balanced r ch/\Deletable l ch/\
 ((c=0/\h=S ch)\/(c=1/\h=ch/\Color l=0/\Color r=0))/\
 (original_color=0->c=0/\Color r=0).
(* Move-red-right can expose a black root with a red right child. The
   searched key is at least that root's key, so only its right branch is used. *)
Definition RightLean(t:Tree)(h:nat):Prop:=
 exists i k l r ch,t=Node i k 0 l r/\Balanced l ch/\Balanced r ch/\Color l=0/\Color r=1/\h=S ch.
Definition SearchReady(t:Tree)(h:nat)(x:Z):Prop:=Deletable t h\/(RightLean t h/\Value t<=x).
Definition RightState(t:Tree)(h:nat)(original_color x:Z):Prop:=
 exists i k c l r ch,t=Node i k c l r/\Balanced l ch/\SearchReady r ch x/\
 ((c=0/\h=S ch)\/(c=1/\h=ch/\Color l=0/\Color r=0))/\
 (original_color=0->c=0/\Color l=0).
Lemma left_state_finish t h col l':LeftState t h col->Balanced l' (match t with Node _ _ c _ _=>if Z.eqb c 0 then Nat.pred h else h|_=>h end)->
 (Color(Left t)=0->Color l'=0)->Balanced(Fixup(WithLeft t l'))h/\(col=0->Color(Fixup(WithLeft t l'))=0).
Proof.
 intros[i[k[c[l[r[ch[-> [Hl[Hr[Hready[Hc Horig]]]]]]]]]]] Hnew Hnewc.
 destruct Hc as[[-> ->]|[-> [-> [Hlc Hrc]]]];cbn[Z.eqb Nat.pred]in Hnew;cbn[WithLeft Left]in *.
 - split;[apply fixup_black_normal;assumption|intros Hcol].
   destruct(Horig Hcol)as[_ Hrc];exact(proj2(fixup_black_right_black i k l' r ch Hnew Hr Hrc)).
 - rewrite(fixup_red_black_children i k l' r ch Hnew Hr (Hnewc Hlc) Hrc).
   split;[constructor;try assumption;apply Hnewc;assumption|intros Hcol;destruct(Horig Hcol)as[Hfalse _];discriminate].
Qed.
Lemma right_state_finish t h col x r':RightState t h col x->Balanced r' (match t with Node _ _ c _ _=>if Z.eqb c 0 then Nat.pred h else h|_=>h end)->
 (Color(Right t)=0->Color r'=0)->Balanced(Fixup(WithRight t r'))h/\(col=0->Color(Fixup(WithRight t r'))=0).
Proof.
 intros[i[k[c[l[r[ch[-> [Hl[Hready[Hc Horig]]]]]]]]]] Hnew Hnewc.
 destruct Hc as[[-> ->]|[-> [-> [Hlc Hrc]]]];cbn[Z.eqb Nat.pred]in Hnew;cbn[WithRight Right]in *.
 - split;[apply fixup_black_normal;assumption|intros Hcol].
   destruct(Horig Hcol)as[_ Hlc];exact(proj2(fixup_black_left_black i k l r' ch Hl Hnew Hlc)).
 - rewrite(fixup_red_black_children i k l r' ch Hl Hnew Hlc (Hnewc Hrc)).
   split;[constructor;try assumption;apply Hnewc;assumption|intros Hcol;destruct(Horig Hcol)as[Hfalse _];discriminate].
Qed.

Lemma move_red_left_state i k l r h:Balanced l h->Balanced r h->Color l=0->Color r=0->
 Color(Left l)=0->Nonempty l=true->LeftState(MoveRedLeft(Node i k 1 l r))h 1.
Proof.
 intros Hl Hr Hlc Hrc Hll Hln.
 destruct(balanced_black_nonempty_shape l h Hl Hlc Hln)as[li[lk[a[b[ch[-> [-> [Ha[Hb Hbc]]]]]]]]].
 cbn[Left]in Hll.
 assert(Hrn:Nonempty r=true)by(apply(balanced_nonempty_above_one r(S ch)Hr);pose proof(balanced_height_positive a ch Ha);lia).
 destruct(balanced_black_nonempty_shape r(S ch)Hr Hrc Hrn)as[ri[rk[d[e[rh[-> [Heq [Hd[He Hec]]]]]]]]].
 assert(rh=ch)by lia;subst rh.
 destruct(balanced_color d ch Hd)as[Hdc|Hdc].
 - unfold MoveRedLeft;cbn[FlipColors Right Left Nonempty andb];rewrite(isred_black d Hdc);cbn[andb].
   exists i,k,0,(Node li lk 1 a b),(Node ri rk 1 d e),ch.
   assert(Hlnew:Balanced(Node li lk 1 a b)ch)by(constructor;assumption).
   assert(Hrnew:Balanced(Node ri rk 1 d e)ch)by(constructor;assumption).
   split;[reflexivity|];split;[exact Hlnew|];split;[exact Hrnew|];split.
   + split;[exact Hlnew|right;left;reflexivity].
   + split;[left;auto|intros Hfalse;discriminate].
 - destruct(red_shape d ch Hd Hdc)as[di[dk[p[q[-> [Hp[Hq[Hpc Hqc]]]]]]]].
   cbn[MoveRedLeft FlipColors Right Left Nonempty IsRed Color andb WithRight RotateRight RotateLeft].
   exists di,dk,1,(Node i k 0(Node li lk 1 a b)p),(Node ri rk 0 q e),(S ch).
   assert(Hlnew:Balanced(Node i k 0(Node li lk 1 a b)p)(S ch))by(constructor;[constructor| |];assumption).
   assert(Hrnew:Balanced(Node ri rk 0 q e)(S ch))by(constructor;assumption).
   split;[reflexivity|];split;[exact Hlnew|];split;[exact Hrnew|];split.
   + split;[exact Hlnew|right;right;reflexivity].
   + split;[right;auto|intros Hfalse;discriminate].
Qed.
Lemma left_state_black i k l r h col:Balanced l h->Balanced r h->Deletable l h->Color r=0->
 LeftState(Node i k 0 l r)(S h)col.
Proof. intros Hl Hr Hready Hrc;exists i,k,0,l,r,h;split;[reflexivity|];split;[exact Hl|];split;[exact Hr|];split;[exact Hready|];split;[left;auto|intros;auto]. Qed.
Lemma left_state_red i k l r h:Balanced l h->Balanced r h->Deletable l h->Color l=0->Color r=0->
 LeftState(Node i k 1 l r)h 1.
Proof. intros Hl Hr Hready Hlc Hrc;exists i,k,1,l,r,h;split;[reflexivity|];split;[exact Hl|];split;[exact Hr|];split;[exact Hready|];split;[right;auto|intros Hfalse;discriminate]. Qed.
Lemma balanced_left_color t h:Balanced t h->Color(Left t)=0\/Color(Left t)=1.
Proof. intros H;destruct H;cbn[Left Color];eauto using balanced_color. Qed.
Lemma color_red_nonempty t:Color t=1->Nonempty t=true.
Proof. destruct t;cbn[Color Nonempty];intros H;[discriminate|reflexivity]. Qed.
Lemma left_state_prepare t h:Deletable t h->Nonempty t=true->LeftState(ShiftLeft t)h(Color t).
Proof.
 intros[Hb Hready]Hn;destruct Hb as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];[discriminate| |].
 - assert(Hlc:Color l=1)by(destruct Hready as[Hempty|[Hred|Hleft]];try discriminate;exact Hleft).
   unfold ShiftLeft;cbn[Left Color];rewrite(color_red_nonempty l Hlc),(isred_red l Hlc);cbn[negb andb].
   apply left_state_black;try assumption;split;[exact Hl|right;left;exact Hlc].
 - destruct(Nonempty l)eqn:Hln.
   + destruct(balanced_left_color l ch Hl)as[Hll|Hll].
     * unfold ShiftLeft;cbn[Left Color];rewrite Hln,(isred_black l Hlc),(isred_black(Left l)Hll);cbn[negb andb].
       apply move_red_left_state;assumption.
     * unfold ShiftLeft;cbn[Left Color];rewrite Hln,(isred_black l Hlc),(isred_red(Left l)Hll);cbn[negb andb].
       apply left_state_red;try assumption;split;[exact Hl|right;right;exact Hll].
   + assert(He:l=Empty)by(destruct l;[reflexivity|discriminate]);subst l.
     cbn[ShiftLeft Left Nonempty Color andb];apply left_state_red;try assumption;try reflexivity;split;[exact Hl|left;reflexivity].
Qed.
Definition ChildHeight(t:Tree)(h:nat):nat:=match t with Node _ _ c _ _=>if Z.eqb c 0 then Nat.pred h else h|_=>h end.
Lemma left_state_child t h col:LeftState t h col->Deletable(Left t)(ChildHeight t h)/\Nonempty t=true.
Proof.
 intros[i[k[c[l[r[ch[-> [Hl[Hr[Hready[Hc Horig]]]]]]]]]]].
 destruct Hc as[[-> ->]|[-> [-> [Hlc Hrc]]]];cbn[ChildHeight Left Nonempty];auto.
Qed.
Lemma left_size_lt t:Nonempty t=true->(Size(Left t)<Size t)%nat.
Proof. destruct t;cbn[Nonempty Left Size];intros;[discriminate|lia]. Qed.
Lemma right_size_lt t:Nonempty t=true->(Size(Right t)<Size t)%nat.
Proof. destruct t;cbn[Nonempty Right Size];intros;[discriminate|lia]. Qed.
Lemma deletable_no_left t h:Deletable t h->Nonempty t=true->Left t=Empty->
 h=1%nat/\Color t=1/\Right t=Empty.
Proof.
 intros[Hb Hready]Hnon Hleft.
 assert(Hc:Color t=1)by(destruct Hready as[He|[Hc|Hc]];[subst t;discriminate|exact Hc|rewrite Hleft in Hc;discriminate]).
 split;[|split;[exact Hc|eapply balanced_no_left_is_leaf;eauto]].
 destruct(red_shape t h Hb Hc)as[i[k[l[r[He[Hl[Hr[Hlc Hrc]]]]]]]].
 rewrite He in Hleft;cbn[Left]in Hleft;subst l;inversion Hl;reflexivity.
Qed.
Lemma delete_min_unroll fuel t:Nonempty(Left t)=true->
 DeleteMinFuel(S fuel)t=Fixup(WithLeft(ShiftLeft t)(DeleteMinFuel fuel(Left(ShiftLeft t)))).
Proof. destruct t as[|i k c l r];[discriminate|destruct l;[discriminate|reflexivity]]. Qed.
Lemma delete_min_balanced fuel:forall t h,(Size t<fuel)%nat->Deletable t h->
 Balanced(DeleteMinFuel fuel t)h/\(Color t=0->Color(DeleteMinFuel fuel t)=0).
Proof.
 induction fuel as[|fuel IH];intros t h Hfuel Hready;[lia|].
 destruct t as[|i k c l r].
 - cbn[DeleteMinFuel];split;[exact(proj1 Hready)|reflexivity].
 - destruct l as[|j v lc a b].
   + destruct(deletable_no_left _ _ Hready eq_refl eq_refl)as[-> [Hc Hr]].
     cbn[Color]in Hc;cbn[DeleteMinFuel];split;[constructor|cbn[Color];intros;lia].
   + rewrite delete_min_unroll by reflexivity.
     pose proof(left_state_prepare _ _ Hready eq_refl)as Hstate.
     destruct(left_state_child _ _ _ Hstate)as[Hchild Hnon].
     assert(Hbound:(Size(Left(ShiftLeft(Node i k c(Node j v lc a b)r)))<fuel)%nat).
     { pose proof(left_size_lt _ Hnon)as Hsz;rewrite shift_left_size in Hsz;lia. }
     destruct(IH _ _ Hbound Hchild)as[Hb Hblack].
     eapply left_state_finish;[exact Hstate|exact Hb|exact Hblack].
Qed.
Lemma right_state_black i k l r h col x:Balanced l h->SearchReady r h x->(col=0->Color l=0)->
 RightState(Node i k 0 l r)(S h)col x.
Proof. intros Hl Hready Hlc;exists i,k,0,l,r,h;split;[reflexivity|];split;[exact Hl|];split;[exact Hready|];split;[left;auto|intros;auto]. Qed.
Lemma right_state_red i k l r h x:Balanced l h->SearchReady r h x->Color l=0->Color r=0->
 RightState(Node i k 1 l r)h 1 x.
Proof. intros Hl Hready Hlc Hrc;exists i,k,1,l,r,h;split;[reflexivity|];split;[exact Hl|];split;[exact Hready|];split;[right;auto|intros Hfalse;discriminate]. Qed.
Lemma move_red_right_state i k l r h x:Balanced l h->Balanced r h->Color l=0->Color r=0->
 Color(Left r)=0->Nonempty r=true->k<=x->RightState(MoveRedRight(Node i k 1 l r))h 1 x.
Proof.
 intros Hl Hr Hlc Hrc Hrl Hrn Hkx.
 destruct(balanced_black_nonempty_shape r h Hr Hrc Hrn)as[ri[rk[d[e[ch[-> [-> [Hd[He Hec]]]]]]]]].
 cbn[Left]in Hrl.
 assert(Hln:Nonempty l=true)by(apply(balanced_nonempty_above_one l(S ch)Hl);pose proof(balanced_height_positive d ch Hd);lia).
 destruct(balanced_black_nonempty_shape l(S ch)Hl Hlc Hln)as[li[lk[a[b[lh[-> [Heq [Ha[Hb Hbc]]]]]]]]].
 assert(lh=ch)by lia;subst lh.
 destruct(balanced_color a ch Ha)as[Hac|Hac].
 - unfold MoveRedRight;cbn[FlipColors Right Left Nonempty andb];rewrite(isred_black a Hac);cbn[andb].
   apply right_state_black.
   + constructor;assumption.
   + left;split;[constructor;assumption|right;left;reflexivity].
   + intros Hfalse;discriminate.
 - destruct(red_shape a ch Ha Hac)as[ai[ak[p[q[-> [Hp[Hq[Hpc Hqc]]]]]]]].
   cbn[MoveRedRight FlipColors Right Left Nonempty IsRed Color andb RotateRight].
   apply right_state_red;try reflexivity.
   + constructor;assumption.
   + right;split;[|exact Hkx].
     exists i,k,b,(Node ri rk 1 d e),ch;split;[reflexivity|];split;[exact Hb|];split.
     * constructor;assumption.
     * repeat split;try assumption;reflexivity.
Qed.
Lemma right_state_child t h col x:RightState t h col x->SearchReady(Right t)(ChildHeight t h)x/\Nonempty t=true.
Proof.
 intros[i[k[c[l[r[ch[-> [Hl[Hready[Hc Horig]]]]]]]]]].
 destruct Hc as[[-> ->]|[-> [-> [Hlc Hrc]]]];cbn[ChildHeight Right Nonempty];auto.
Qed.
Lemma right_state_prepare t h x:SearchReady t h x->Nonempty t=true->Value t<=x->
 RightState(ShiftRight(TurnRight t))h(Color t)x.
Proof.
 intros[[Hb Hready]|[Hlean Htarget]]Hnon Hkx.
 - destruct Hb as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];[discriminate| |].
   + assert(Hlc:Color l=1)by(destruct Hready as[He|[Hc|Hc]];try discriminate;exact Hc).
     destruct(red_shape l ch Hl Hlc)as[li[lk[a[b[-> [Ha[Hb[Hac Hbc]]]]]]]].
     cbn[TurnRight Left IsRed Color RotateRight ShiftRight Right Nonempty negb andb].
     apply right_state_black;[exact Ha| |intros;exact Hac].
     left;split;[constructor;assumption|right;left;reflexivity].
   + unfold TurnRight;cbn[Left Color]in *;rewrite(isred_black l Hlc).
     destruct(Nonempty r)eqn:Hrn.
     * destruct(balanced_left_color r ch Hr)as[Hrl|Hrl].
       -- unfold ShiftRight;cbn[Right];rewrite Hrn,(isred_black r Hrc),(isred_black(Left r)Hrl);cbn[negb andb].
          apply move_red_right_state;assumption.
       -- unfold ShiftRight;cbn[Right];rewrite Hrn,(isred_black r Hrc),(isred_red(Left r)Hrl);cbn[negb andb].
          apply right_state_red;try assumption;left;split;[exact Hr|right;right;exact Hrl].
     * assert(He:r=Empty)by(destruct r;[reflexivity|discriminate]);subst r.
       cbn[ShiftRight Right Nonempty andb];apply right_state_red;try assumption;try reflexivity;left;split;[exact Hr|left;reflexivity].
 - destruct Hlean as[i[k[l[r[ch[-> [Hl[Hr[Hlc[Hrc ->]]]]]]]]]].
   unfold TurnRight;cbn[Left Color];rewrite(isred_black l Hlc).
   unfold ShiftRight;cbn[Right];rewrite(color_red_nonempty r Hrc),(isred_red r Hrc);cbn[negb andb].
   apply right_state_black;[exact Hl| |intros;exact Hlc].
   left;split;[exact Hr|right;left;exact Hrc].
Qed.
Lemma search_left_strict t h x:SearchReady t h x->x<Value t->Deletable t h.
Proof. intros[H|[H Hx]]Hlt;[exact H|lia]. Qed.
Lemma search_turned_no_right t h x:SearchReady t h x->Nonempty t=true->
 Nonempty(Right(TurnRight t))=false->h=1%nat/\Color t=1.
Proof.
 intros[[Hb Hready]|[Hlean Htarget]]Hnon Hempty.
 - destruct Hb as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];[discriminate| |].
   + assert(Hlc:Color l=1)by(destruct Hready as[He|[Hc|Hc]];try discriminate;exact Hc).
     destruct(red_shape l ch Hl Hlc)as[li[lk[a[b[-> Hrest]]]]].
     cbn[TurnRight Left IsRed Color RotateRight Right Nonempty]in Hempty;discriminate.
   + unfold TurnRight in Hempty;cbn[Left]in Hempty;rewrite(isred_black l Hlc)in Hempty.
     cbn[Right]in Hempty;assert(He:r=Empty)by(destruct r;[reflexivity|discriminate]);subst r.
     inversion Hr;subst;split;reflexivity.
 - destruct Hlean as[i[k[l[r[ch[-> [Hl[Hr[Hlc[Hrc ->]]]]]]]]]].
   unfold TurnRight in Hempty;cbn[Left]in Hempty;rewrite(isred_black l Hlc)in Hempty.
   cbn[Right]in Hempty;rewrite(color_red_nonempty r Hrc)in Hempty;discriminate.
Qed.
Lemma ordered_equal_right_strict t h x:Ordered t->SearchReady(Right t)h x->x=Value t->Deletable(Right t)h.
Proof.
 intros Hord[H|[Hlean Htarget]]Hx;[exact H|].
 destruct Hlean as[i[k[l[r[ch[He Hrest]]]]]].
 assert(Hn:Nonempty(Right t)=true)by(rewrite He;reflexivity).
 pose proof(ordered_right_root t Hord Hn);lia.
Qed.
Lemma right_state_with_value t h col x v:RightState t h col x->RightState(WithValue t v)h col x.
Proof. intros[i[k[c[l[r[ch[-> H]]]]]]];exists i,v,c,l,r,ch;split;[reflexivity|exact H]. Qed.
Lemma with_value_right t r v:WithValue(WithRight t r)v=WithRight(WithValue t v)r.
Proof. destruct t;reflexivity. Qed.
Lemma right_with_value t v:Right(WithValue t v)=Right t.
Proof. destruct t;reflexivity. Qed.
Lemma value_child_height t v h:ChildHeight(WithValue t v)h=ChildHeight t h.
Proof. destruct t;reflexivity. Qed.
Lemma with_right_self t:WithRight t(Right t)=t.
Proof. destruct t;reflexivity. Qed.
Lemma right_state_finish_value t h col x r' v:RightState t h col x->Balanced r'(ChildHeight t h)->
 (Color(Right t)=0->Color r'=0)->Balanced(Fixup(WithValue(WithRight t r')v))h/\
 (col=0->Color(Fixup(WithValue(WithRight t r')v))=0).
Proof.
 intros Hstate Hb Hc;rewrite with_value_right.
 eapply right_state_finish;[apply right_state_with_value;exact Hstate| |].
 - change(Balanced r'(ChildHeight(WithValue t v)h));rewrite value_child_height;exact Hb.
 - rewrite right_with_value;exact Hc.
Qed.
Lemma search_ready_empty h x:SearchReady Empty h x->h=1%nat.
Proof.
 intros[[H Hready]|[Hlean Htarget]];[inversion H;reflexivity|].
 destruct Hlean as[i[k[l[r[ch[He Hrest]]]]]];discriminate.
Qed.
Lemma delete_fuel_balanced fuel:forall t h x,(Size t<fuel)%nat->Ordered t->SearchReady t h x->
 Balanced(DeleteFuel fuel t x)h/\(Color t=0->Color(DeleteFuel fuel t x)=0).
Proof.
 induction fuel as[|fuel IH];intros t h x Hfuel Hord Hready;[lia|].
 destruct t as[|i k c l r].
 - pose proof(search_ready_empty _ _ Hready)as ->;cbn[DeleteFuel];split;[constructor|reflexivity].
 - cbn[DeleteFuel Value];destruct(Z.ltb x k)eqn:Hlt.
   + apply Z.ltb_lt in Hlt.
     assert(Hstrict:Deletable(Node i k c l r)h)by(eapply search_left_strict;[exact Hready|exact Hlt]).
     pose proof(left_state_prepare _ _ Hstrict eq_refl)as Hstate.
     destruct(left_state_child _ _ _ Hstate)as[Hchild Hnon].
     assert(Hbound:(Size(Left(ShiftLeft(Node i k c l r)))<fuel)%nat).
     { pose proof(left_size_lt _ Hnon)as Hsz;rewrite shift_left_size in Hsz;lia. }
     destruct(IH _ _ x Hbound (ordered_left _ (shift_left_ordered _ Hord))(or_introl Hchild))as[Hb Hblack].
     eapply left_state_finish;[exact Hstate|exact Hb|exact Hblack].
   + apply Z.ltb_ge in Hlt.
     pose proof(right_state_prepare _ _ _ Hready eq_refl Hlt)as Hstate.
     destruct(andb(Z.eqb x(Value(TurnRight(Node i k c l r))))(negb(Nonempty(Right(TurnRight(Node i k c l r))))))eqn:Hearly.
     * apply andb_true_iff in Hearly;destruct Hearly as[Heq Hempty];apply negb_true_iff in Hempty.
       destruct(search_turned_no_right _ _ _ Hready eq_refl Hempty)as[-> Hc].
       split;[constructor|cbn[Color]in Hc;cbn[Color];intros;lia].
     * set(current:=ShiftRight(TurnRight(Node i k c l r)))in *.
       destruct(right_state_child _ _ _ _ Hstate)as[Hchild Hnon].
       assert(Hbound:(Size(Right current)<fuel)%nat).
       { pose proof(right_size_lt _ Hnon)as Hsz;unfold current in Hsz;rewrite shift_right_size,turn_right_size in Hsz;unfold current;lia. }
       assert(Hordcur:Ordered current)by(unfold current;apply shift_right_ordered;apply turn_right_ordered;exact Hord).
       destruct(Z.eqb x(Value current))eqn:Hmatch.
       -- apply Z.eqb_eq in Hmatch.
          assert(Hstrict:Deletable(Right current)(ChildHeight current h))by(eapply ordered_equal_right_strict;eauto).
          destruct(Nonempty(MinNode(Right current)))eqn:Hmin.
          ++ destruct(delete_min_balanced fuel _ _ Hbound Hstrict)as[Hb Hblack].
             eapply right_state_finish_value;[exact Hstate|exact Hb|exact Hblack].
          ++ rewrite <-(with_right_self current).
             eapply right_state_finish;[exact Hstate|exact(proj1 Hstrict)|intros Hc;exact Hc].
       -- destruct(IH _ _ x Hbound (ordered_right _ Hordcur) Hchild)as[Hb Hblack].
          eapply right_state_finish;[exact Hstate|exact Hb|exact Hblack].
Qed.
Lemma delete_balanced t h x:Balanced t h->Color t=0->Ordered t->
 exists final_height,Balanced(Delete t x)final_height/\Color(Delete t x)=0.
Proof.
 intros Hb Hc Hord;destruct(ready_to_delete_deletable t h Hb Hc)as[ch Hready].
 assert(Hbound:(Size(ReadyToDelete t)<S(Size t))%nat)by(rewrite ready_to_delete_size;lia).
 destruct(delete_fuel_balanced(S(Size t))_ ch x Hbound(ready_to_delete_ordered t Hord)(or_introl Hready))as[Hresult Hblack].
 unfold Delete;apply blacken_almost with(h:=ch);constructor;exact Hresult.
Qed.
Lemma delete_final_balanced keys x:exists final_height,
 Balanced(DeleteFinal keys x)final_height/\Color(DeleteFinal keys x)=0.
Proof.
 destruct(build_balanced keys)as[h[Hb Hc]].
 unfold DeleteFinal;eapply delete_balanced;[exact Hb|exact Hc|apply build_ordered].
Qed.

Print Assumptions fixup_black_right_black.
Print Assumptions fixup_black_left_black.
Print Assumptions fixup_red_black_children.
Print Assumptions left_state_finish.
Print Assumptions right_state_finish.
Print Assumptions move_red_left_state.
Print Assumptions left_state_black.
Print Assumptions left_state_red.
Print Assumptions balanced_left_color.
Print Assumptions color_red_nonempty.
Print Assumptions left_state_prepare.
Print Assumptions left_state_child.
Print Assumptions left_size_lt.
Print Assumptions right_size_lt.
Print Assumptions deletable_no_left.
Print Assumptions delete_min_unroll.
Print Assumptions delete_min_balanced.
Print Assumptions right_state_black.
Print Assumptions right_state_red.
Print Assumptions move_red_right_state.
Print Assumptions right_state_child.
Print Assumptions right_state_prepare.
Print Assumptions search_left_strict.
Print Assumptions search_turned_no_right.
Print Assumptions ordered_equal_right_strict.
Print Assumptions right_state_with_value.
Print Assumptions with_value_right.
Print Assumptions right_with_value.
Print Assumptions value_child_height.
Print Assumptions with_right_self.
Print Assumptions right_state_finish_value.
Print Assumptions search_ready_empty.
Print Assumptions delete_fuel_balanced.
Print Assumptions delete_balanced.
Print Assumptions delete_final_balanced.
