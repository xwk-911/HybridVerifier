Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma set_color_elements:forall t c,Elements(SetColor t c)=Elements t.
Proof. intros [|i k col l r]c;reflexivity. Qed.
Lemma rotate_left_elements:forall t,Elements(RotateLeft t)=Elements t.
Proof.
 intros [|i k col l r];[reflexivity|destruct r as[|j v c a b];cbn[RotateLeft Elements];try reflexivity].
 rewrite <- app_assoc;reflexivity.
Qed.
Lemma rotate_right_elements:forall t,Elements(RotateRight t)=Elements t.
Proof.
 intros [|i k col l r];[reflexivity|destruct l as[|j v c a b];cbn[RotateRight Elements];try reflexivity].
 rewrite <- app_assoc;reflexivity.
Qed.
Lemma flip_colors_elements:forall t,Elements(FlipColors t)=Elements t.
Proof. intros [|i k col l r];[reflexivity|destruct l;destruct r;reflexivity]. Qed.
Lemma fixup_elements:forall t,Elements(Fixup t)=Elements t.
Proof.
 intros t;unfold Fixup.
 remember(if andb(IsRed(Right t))(negb(IsRed(Left t)))then RotateLeft t else t)as first.
 remember(if andb(IsRed(Left first))(IsRed(Left(Left first)))then RotateRight first else first)as second.
 destruct(andb(IsRed(Left second))(IsRed(Right second)));
 try rewrite flip_colors_elements;subst second;
 destruct(andb(IsRed(Left first))(IsRed(Left(Left first))));
 try rewrite rotate_right_elements;subst first;
 destruct(andb(IsRed(Right t))(negb(IsRed(Left t))));
 try rewrite rotate_left_elements;reflexivity.
Qed.
Lemma set_color_size:forall t c,Size(SetColor t c)=Size t.
Proof. intros [|i k col l r]c;reflexivity. Qed.
Lemma rotate_left_size:forall t,Size(RotateLeft t)=Size t.
Proof. intros [|i k col l r];[reflexivity|destruct r;cbn[RotateLeft Size];lia]. Qed.
Lemma rotate_right_size:forall t,Size(RotateRight t)=Size t.
Proof. intros [|i k col l r];[reflexivity|destruct l;cbn[RotateRight Size];lia]. Qed.
Lemma flip_colors_size:forall t,Size(FlipColors t)=Size t.
Proof. intros [|i k col l r];[reflexivity|destruct l;destruct r;reflexivity]. Qed.
Lemma fixup_size:forall t,Size(Fixup t)=Size t.
Proof.
 intros t;unfold Fixup.
 remember(if andb(IsRed(Right t))(negb(IsRed(Left t)))then RotateLeft t else t)as first.
 remember(if andb(IsRed(Left first))(IsRed(Left(Left first)))then RotateRight first else first)as second.
 destruct(andb(IsRed(Left second))(IsRed(Right second)));
 try rewrite flip_colors_size;subst second;
 destruct(andb(IsRed(Left first))(IsRed(Left(Left first))));
 try rewrite rotate_right_size;subst first;
 destruct(andb(IsRed(Right t))(negb(IsRed(Left t))));
 try rewrite rotate_left_size;reflexivity.
Qed.
Lemma insert_membership:forall t x fresh q,
 In q(Elements(Insert t x fresh))<->q=x\/In q(Elements t).
Proof.
 induction t as[|i k c l IHl r IHr];intros x fresh q;cbn[Insert].
 - simpl;intuition congruence.
 - destruct(Z.ltb x k)eqn:Hlt.
   + rewrite fixup_elements;cbn[Elements];rewrite !in_app_iff,IHl;cbn;intuition congruence.
   + destruct(Z.ltb k x)eqn:Hgt.
     * rewrite fixup_elements;cbn[Elements];rewrite !in_app_iff;cbn;rewrite IHr;intuition congruence.
     * apply Z.ltb_ge in Hlt;apply Z.ltb_ge in Hgt;assert(x=k)by lia;subst x.
       rewrite fixup_elements;cbn[Elements];rewrite !in_app_iff;cbn;intuition congruence.
Qed.
Lemma insert_size_bounds:forall t x fresh,
 (Size t<=Size(Insert t x fresh)<=S(Size t))%nat.
Proof.
 induction t as[|i k c l IHl r IHr];intros x fresh;cbn[Insert].
 - cbn[Size];lia.
 - destruct(Z.ltb x k).
   + rewrite fixup_size;cbn[Size];pose proof(IHl x fresh);lia.
   + destruct(Z.ltb k x);rewrite fixup_size;cbn[Size];[pose proof(IHr x fresh);lia|lia].
Qed.
Lemma build_step_membership:forall t x q,
 In q(Elements(BuildStep t x))<->q=x\/In q(Elements t).
Proof. intros;unfold BuildStep,Blacken;rewrite set_color_elements;apply insert_membership. Qed.
Lemma build_membership:forall keys q,In q(Elements(Build keys))<->In q keys.
Proof.
 assert(H:forall keys t q,In q(Elements(fold_left BuildStep keys t))<->In q keys\/In q(Elements t)).
 { induction keys as[|x tail IH];intros t q;cbn[fold_left].
   - cbn;tauto.
   - rewrite IH,build_step_membership;cbn;intuition congruence. }
 intros keys q;unfold Build;rewrite H;simpl;tauto.
Qed.
Lemma preorder_length:forall t,length(Preorder t)=(2*Size t)%nat.
Proof. induction t;cbn[Preorder Size length];[reflexivity|rewrite length_app;lia]. Qed.
Lemma set_color_ordered:forall t c,Ordered t->Ordered(SetColor t c).
Proof. intros [|i k col l r]c;cbn[SetColor Ordered];auto. Qed.
Lemma flip_colors_ordered:forall t,Ordered t->Ordered(FlipColors t).
Proof. intros [|i k col l r];[cbn;auto|destruct l;destruct r;cbn[FlipColors Ordered Elements];tauto]. Qed.
Lemma rotate_left_ordered:forall t,Ordered t->Ordered(RotateLeft t).
Proof.
 intros [|i k col l r]H;[exact H|].
 destruct r as[|j v rc a b];[exact H|].
 cbn[RotateLeft Ordered Elements]in *.
 destruct H as[Hl[Hr[Hlk Hkr]]];destruct Hr as[Ha[Hb[Hav Hvb]]].
 apply Forall_app in Hkr;destruct Hkr as[Hka Hrest].
 inversion Hrest as[|z zs Hkv Hkb];subst.
 split.
 - repeat split;assumption.
 - split;[exact Hb|split;[|exact Hvb]].
   apply Forall_app;split.
   + apply Forall_forall;intros z Hz.
     rewrite Forall_forall in Hlk;specialize(Hlk z Hz);lia.
   + constructor;assumption.
Qed.
Lemma rotate_right_ordered:forall t,Ordered t->Ordered(RotateRight t).
Proof.
 intros [|i k col l r]H;[exact H|].
 destruct l as[|j v lc a b];[exact H|].
 cbn[RotateRight Ordered Elements]in *.
 destruct H as[Hl[Hr[Hlk Hkr]]];destruct Hl as[Ha[Hb[Hav Hvb]]].
 apply Forall_app in Hlk;destruct Hlk as[Hak Hrest].
 inversion Hrest as[|z zs Hvk Hbk];subst.
 split;[exact Ha|split].
 - repeat split;assumption.
 - split;[exact Hav|].
   apply Forall_app;split;[exact Hvb|constructor;[exact Hvk|]].
   apply Forall_forall;intros z Hz.
   rewrite Forall_forall in Hkr;specialize(Hkr z Hz);lia.
Qed.
Lemma fixup_ordered:forall t,Ordered t->Ordered(Fixup t).
Proof.
 intros t H;unfold Fixup.
 remember(if andb(IsRed(Right t))(negb(IsRed(Left t)))then RotateLeft t else t)as first.
 remember(if andb(IsRed(Left first))(IsRed(Left(Left first)))then RotateRight first else first)as second.
 destruct(andb(IsRed(Left second))(IsRed(Right second)));
 try apply flip_colors_ordered;subst second;
 destruct(andb(IsRed(Left first))(IsRed(Left(Left first))));
 try apply rotate_right_ordered;subst first;
 destruct(andb(IsRed(Right t))(negb(IsRed(Left t))));
 try apply rotate_left_ordered;exact H.
Qed.
Lemma insert_forall:forall(P:Z->Prop)t x fresh,
 P x->Forall P(Elements t)->Forall P(Elements(Insert t x fresh)).
Proof.
 intros P t x fresh Hx Ht;apply Forall_forall;intros q Hq.
 apply insert_membership in Hq;destruct Hq as[Heq|Hin];[subst;exact Hx|].
 rewrite Forall_forall in Ht;exact(Ht q Hin).
Qed.
Lemma insert_ordered:forall t x fresh,Ordered t->Ordered(Insert t x fresh).
Proof.
 induction t as[|i k col l IHl r IHr];intros x fresh H;cbn[Insert].
 - cbn[Ordered Elements];repeat split;constructor.
 - destruct(Z.ltb x k)eqn:Hlt;apply fixup_ordered.
   + cbn[Ordered];destruct H as[Hl[Hr[Hlk Hkr]]].
     split;[apply IHl;exact Hl|split;[exact Hr|split;[|exact Hkr]]].
     apply insert_forall;[apply Z.ltb_lt;exact Hlt|exact Hlk].
   + destruct(Z.ltb k x)eqn:Hgt.
     * cbn[Ordered];destruct H as[Hl[Hr[Hlk Hkr]]].
       split;[exact Hl|split;[apply IHr;exact Hr|split;[exact Hlk|]]].
       apply insert_forall;[apply Z.ltb_lt;exact Hgt|exact Hkr].
     * exact H.
Qed.
Lemma build_ordered:forall keys,Ordered(Build keys).
Proof.
 assert(H:forall keys t,Ordered t->Ordered(fold_left BuildStep keys t)).
 { induction keys as[|x tail IH];intros t Ht;cbn[fold_left];[exact Ht|].
   apply IH;unfold BuildStep,Blacken;apply set_color_ordered;apply insert_ordered;exact Ht. }
 intros keys;unfold Build;apply H;exact I.
Qed.
Print Assumptions set_color_ordered.
Print Assumptions flip_colors_ordered.
Print Assumptions rotate_left_ordered.
Print Assumptions rotate_right_ordered.
Print Assumptions fixup_ordered.
Print Assumptions insert_forall.
Print Assumptions insert_ordered.
Print Assumptions build_ordered.
Print Assumptions set_color_elements.
Print Assumptions rotate_left_elements.
Print Assumptions rotate_right_elements.
Print Assumptions flip_colors_elements.
Print Assumptions fixup_elements.
Print Assumptions set_color_size.
Print Assumptions rotate_left_size.
Print Assumptions rotate_right_size.
Print Assumptions flip_colors_size.
Print Assumptions fixup_size.
Print Assumptions insert_membership.
Print Assumptions insert_size_bounds.
Print Assumptions build_step_membership.
Print Assumptions build_membership.
Print Assumptions preorder_length.
