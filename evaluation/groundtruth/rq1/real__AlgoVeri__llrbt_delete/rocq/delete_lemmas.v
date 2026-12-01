Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.llrbt_delete.rocq Require Export spec_lib math_audit balance_audit.
Import ListNotations.
Local Open Scope Z_scope.
Lemma with_right_elements t r:Elements r=Elements(Right t)->Elements(WithRight t r)=Elements t.
Proof. destruct t;cbn[WithRight Right Elements];intros H;[reflexivity|rewrite H;reflexivity]. Qed.
Lemma with_right_size t r:Size r=Size(Right t)->Size(WithRight t r)=Size t.
Proof. destruct t;cbn[WithRight Right Size];intros H;[reflexivity|rewrite H;reflexivity]. Qed.
Lemma with_left_elements t l:Elements l=Elements(Left t)->Elements(WithLeft t l)=Elements t.
Proof. destruct t;cbn[WithLeft Left Elements];intros H;[reflexivity|rewrite H;reflexivity]. Qed.
Lemma with_left_size t l:Size l=Size(Left t)->Size(WithLeft t l)=Size t.
Proof. destruct t;cbn[WithLeft Left Size];intros H;[reflexivity|rewrite H;reflexivity]. Qed.
Lemma move_red_left_elements t:Elements(MoveRedLeft t)=Elements t.
Proof. unfold MoveRedLeft;destruct(andb _ _);[rewrite flip_colors_elements,rotate_left_elements,with_right_elements by apply rotate_right_elements|];apply flip_colors_elements. Qed.
Lemma move_red_left_size t:Size(MoveRedLeft t)=Size t.
Proof. unfold MoveRedLeft;destruct(andb _ _);[rewrite flip_colors_size,rotate_left_size,with_right_size by apply rotate_right_size|];apply flip_colors_size. Qed.
Lemma move_red_right_elements t:Elements(MoveRedRight t)=Elements t.
Proof. unfold MoveRedRight;destruct(andb _ _);[rewrite flip_colors_elements,rotate_right_elements|];apply flip_colors_elements. Qed.
Lemma move_red_right_size t:Size(MoveRedRight t)=Size t.
Proof. unfold MoveRedRight;destruct(andb _ _);[rewrite flip_colors_size,rotate_right_size|];apply flip_colors_size. Qed.
Lemma shift_left_elements t:Elements(ShiftLeft t)=Elements t.
Proof. unfold ShiftLeft;destruct(andb _ _);auto using move_red_left_elements. Qed.
Lemma shift_left_size t:Size(ShiftLeft t)=Size t.
Proof. unfold ShiftLeft;destruct(andb _ _);auto using move_red_left_size. Qed.
Lemma shift_right_elements t:Elements(ShiftRight t)=Elements t.
Proof. unfold ShiftRight;destruct(andb _ _);auto using move_red_right_elements. Qed.
Lemma shift_right_size t:Size(ShiftRight t)=Size t.
Proof. unfold ShiftRight;destruct(andb _ _);auto using move_red_right_size. Qed.
Lemma turn_right_elements t:Elements(TurnRight t)=Elements t.
Proof. unfold TurnRight;destruct(IsRed(Left t));auto using rotate_right_elements. Qed.
Lemma turn_right_size t:Size(TurnRight t)=Size t.
Proof. unfold TurnRight;destruct(IsRed(Left t));auto using rotate_right_size. Qed.
Lemma ready_to_delete_elements t:Elements(ReadyToDelete t)=Elements t.
Proof. unfold ReadyToDelete;destruct(andb _ _);auto using set_color_elements. Qed.
Lemma ready_to_delete_size t:Size(ReadyToDelete t)=Size t.
Proof. unfold ReadyToDelete;destruct(andb _ _);auto using set_color_size. Qed.
Lemma min_node_nonempty t:Nonempty(MinNode t)=Nonempty t.
Proof. induction t as[|i k c l IH r IHr];[reflexivity|destruct l;[reflexivity|exact IH]]. Qed.
Lemma min_node_has_no_left t:Left(MinNode t)=Empty.
Proof. induction t as[|i k c l IH r IHr];[reflexivity|destruct l;[reflexivity|exact IH]]. Qed.
Lemma min_node_in t:Nonempty t=true->In(Value(MinNode t))(Elements t).
Proof.
 induction t as[|i k c l IH r IHr];intros H;[discriminate|].
 destruct l as[|j v lc a b].
 - change(In k(k::Elements r));left;reflexivity.
 - change(In(Value(MinNode(Node j v lc a b)))(Elements(Node j v lc a b)++k::Elements r)).
   apply in_or_app;left;apply IH;reflexivity.
Qed.
Lemma min_node_lower_bound t:Ordered t->Nonempty t=true->
 Forall(fun q=>Value(MinNode t)<=q)(Elements t).
Proof.
 induction t as[|i k c l IH r IHr];intros Hord Hnon;[discriminate|].
 cbn[Ordered]in Hord;destruct Hord as[Hl[Hr[Hlk Hkr]]].
 destruct l as[|j v lc a b].
 - change(Forall(fun q=>k<=q)(k::Elements r));constructor;[lia|].
   apply Forall_forall;intros q Hq;rewrite Forall_forall in Hkr;specialize(Hkr q Hq);lia.
 - change(Forall(fun q=>Value(MinNode(Node j v lc a b))<=q)(Elements(Node j v lc a b)++k::Elements r)).
   assert(Hsmall:Value(MinNode(Node j v lc a b))<k).
   { rewrite Forall_forall in Hlk;apply Hlk;apply min_node_in;reflexivity. }
   apply Forall_app;split;[apply IH;[exact Hl|reflexivity]|constructor;[lia|]].
   apply Forall_forall;intros q Hq;rewrite Forall_forall in Hkr;specialize(Hkr q Hq);lia.
Qed.
Lemma balanced_black_height_one t:Balanced t 1->Color t=0->t=Empty.
Proof. intros Hb Hc;inversion Hb;subst;try reflexivity;cbn[Color]in Hc;try discriminate.
 match goal with H:Balanced _ 0|-_=>pose proof(balanced_height_positive _ _ H);lia end. Qed.
Lemma balanced_no_left_is_leaf t h:Balanced t h->Left t=Empty->Right t=Empty.
Proof.
 intros H;destruct H as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];[reflexivity| |];cbn[Left Right];intros ->;
 inversion Hl;subst;apply balanced_black_height_one;assumption.
Qed.
Lemma balanced_min_is_leaf t h:Balanced t h->Left(MinNode t)=Empty/\Right(MinNode t)=Empty.
Proof.
 intros H;induction H as[|i k l r ch Hl IHl Hr IHr Hrc|i k l r ch Hl IHl Hr IHr Hlc Hrc].
 - split;reflexivity.
 - destruct l as[|j v lc a b];[split;[reflexivity|]|exact IHl].
   cbn[MinNode Right];inversion Hl;subst;apply balanced_black_height_one;assumption.
 - destruct l as[|j v lc a b];[split;[reflexivity|]|exact IHl].
   cbn[MinNode Right];inversion Hl;subst;apply balanced_black_height_one;assumption.
Qed.

Definition Deletable(t:Tree)(h:nat):Prop:=Balanced t h/\(t=Empty\/Color t=1\/Color(Left t)=1).
Lemma ready_to_delete_deletable t h:Balanced t h->Color t=0->exists ch,Deletable(ReadyToDelete t)ch.
Proof.
 intros H;destruct H as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];intros Hc;[exists 1%nat;split;[constructor|auto]| |discriminate].
 destruct(balanced_color l ch Hl)as[Hlc|Hlc].
 - exists ch;unfold ReadyToDelete;cbn[Left Right];rewrite(isred_black l Hlc),(isred_black r Hrc);cbn[andb negb SetColor].
   split;[constructor;assumption|right;left;reflexivity].
 - exists(S ch);unfold ReadyToDelete;cbn[Left Right];rewrite(isred_red l Hlc);cbn[andb negb].
   split;[constructor;assumption|right;right;exact Hlc].
Qed.
Lemma balanced_black_nonempty_shape t h:Balanced t h->Color t=0->Nonempty t=true->
 exists i k l r ch,t=Node i k 0 l r/\h=S ch/\Balanced l ch/\Balanced r ch/\Color r=0.
Proof.
 intros H;destruct H as[|i k l r ch Hl Hr Hrc|i k l r ch Hl Hr Hlc Hrc];cbn[Color Nonempty];intros Hc Hn;try discriminate.
 exists i,k,l,r,ch;auto.
Qed.
Lemma balanced_nonempty_above_one t h:Balanced t h->(1<h)%nat->Nonempty t=true.
Proof. destruct t;[intros H Hh;inversion H;lia|reflexivity]. Qed.
Lemma ordered_left t:Ordered t->Ordered(Left t).
Proof. destruct t;cbn[Ordered Left];tauto. Qed.
Lemma ordered_right t:Ordered t->Ordered(Right t).
Proof. destruct t;cbn[Ordered Right];tauto. Qed.
Lemma with_right_ordered t r:Ordered t->Ordered r->Elements r=Elements(Right t)->Ordered(WithRight t r).
Proof. destruct t;cbn[Ordered WithRight Right];intros H Hr Heq;[exact I|rewrite Heq in *;tauto]. Qed.
Lemma with_left_ordered t l:Ordered t->Ordered l->Elements l=Elements(Left t)->Ordered(WithLeft t l).
Proof. destruct t;cbn[Ordered WithLeft Left];intros H Hl Heq;[exact I|rewrite Heq in *;tauto]. Qed.
Lemma move_red_left_ordered t:Ordered t->Ordered(MoveRedLeft t).
Proof.
 intros H;unfold MoveRedLeft;destruct(andb _ _);[|apply flip_colors_ordered;exact H].
 apply flip_colors_ordered;apply rotate_left_ordered;apply with_right_ordered.
 - apply flip_colors_ordered;exact H.
 - apply rotate_right_ordered;apply ordered_right;apply flip_colors_ordered;exact H.
 - apply rotate_right_elements.
Qed.
Lemma move_red_right_ordered t:Ordered t->Ordered(MoveRedRight t).
Proof. intros H;unfold MoveRedRight;destruct(andb _ _);[apply flip_colors_ordered;apply rotate_right_ordered|];apply flip_colors_ordered;exact H. Qed.
Lemma shift_left_ordered t:Ordered t->Ordered(ShiftLeft t).
Proof. unfold ShiftLeft;destruct(andb _ _);auto using move_red_left_ordered. Qed.
Lemma shift_right_ordered t:Ordered t->Ordered(ShiftRight t).
Proof. unfold ShiftRight;destruct(andb _ _);auto using move_red_right_ordered. Qed.
Lemma turn_right_ordered t:Ordered t->Ordered(TurnRight t).
Proof. unfold TurnRight;destruct(IsRed(Left t));auto using rotate_right_ordered. Qed.
Lemma ready_to_delete_ordered t:Ordered t->Ordered(ReadyToDelete t).
Proof. unfold ReadyToDelete;destruct(andb _ _);auto using set_color_ordered. Qed.
Lemma value_in t:Nonempty t=true->In(Value t)(Elements t).
Proof. destruct t;[discriminate|intros;cbn[Value Elements];apply in_or_app;right;left;reflexivity]. Qed.
Lemma ordered_right_root t:Ordered t->Nonempty(Right t)=true->Value t<Value(Right t).
Proof. destruct t;[discriminate|cbn[Ordered Right Value];intros[Hl[Hr[Hlk Hkr]]]Hnon;rewrite Forall_forall in Hkr;apply Hkr;apply value_in;exact Hnon]. Qed.
Lemma min_node_left t:Nonempty(Left t)=true->MinNode t=MinNode(Left t).
Proof. destruct t as[|i k c l r];[discriminate|destruct l;[discriminate|reflexivity]]. Qed.
Lemma move_red_left_keeps_left t:Nonempty(Left t)=true->Nonempty(Left(MoveRedLeft t))=true.
Proof.
 destruct t as[|i k c l r];[discriminate|destruct l as[|li lk lc a b];[discriminate|]].
 intros H;destruct r as[|ri rk rc d e];[reflexivity|].
 destruct d as[|di dk dc p q];[reflexivity|].
 unfold MoveRedLeft;cbn[FlipColors Right Left Nonempty andb].
 destruct(IsRed(Node di dk dc p q));reflexivity.
Qed.
Lemma shift_left_keeps_left t:Nonempty(Left t)=true->Nonempty(Left(ShiftLeft t))=true.
Proof. unfold ShiftLeft;destruct(andb _ _);auto using move_red_left_keeps_left. Qed.
Lemma min_value_same_elements t u:Ordered t->Ordered u->Nonempty t=true->Nonempty u=true->Elements u=Elements t->
 Value(MinNode u)=Value(MinNode t).
Proof.
 intros Ht Hu Htn Hun Heq.
 pose proof(min_node_lower_bound t Ht Htn)as Hlo;pose proof(min_node_lower_bound u Hu Hun)as Hhi.
 rewrite Forall_forall in Hlo,Hhi.
 specialize(Hlo(Value(MinNode u))ltac:(rewrite<-Heq;apply min_node_in;exact Hun)).
 specialize(Hhi(Value(MinNode t))ltac:(rewrite Heq;apply min_node_in;exact Htn));lia.
Qed.
Lemma forall_subset(P:Z->Prop)(xs ys:list Z):Forall P xs->(forall q,In q ys->In q xs)->Forall P ys.
Proof. rewrite !Forall_forall;intros H Hsub q Hq;apply H;apply Hsub;exact Hq. Qed.
Lemma value_flip t:Value(FlipColors t)=Value t.
Proof. destruct t;[reflexivity|destruct t1;destruct t2;reflexivity]. Qed.
Lemma value_with_right t r:Value(WithRight t r)=Value t.
Proof. destruct t;reflexivity. Qed.
Lemma nonempty_flip t:Nonempty(FlipColors t)=Nonempty t.
Proof. destruct t;[reflexivity|destruct t1;destruct t2;reflexivity]. Qed.
Lemma nonempty_with_right t r:Nonempty(WithRight t r)=Nonempty t.
Proof. destruct t;reflexivity. Qed.
Lemma rotate_left_value_ge t:Ordered t->Nonempty t=true->Value t<=Value(RotateLeft t).
Proof.
 destruct t as[|i k c l r];[discriminate|destruct r as[|j v rc a b];[cbn[RotateLeft Value];lia|]].
 cbn[Ordered Value RotateLeft Elements];intros[Hl[Hr[Hlk Hkr]]]Hnon.
 rewrite Forall_forall in Hkr;assert(k<v)by(apply Hkr;apply in_or_app;right;left;reflexivity);lia.
Qed.
Lemma rotate_right_value_le t:Ordered t->Nonempty t=true->Value(RotateRight t)<=Value t.
Proof.
 destruct t as[|i k c l r];[discriminate|destruct l as[|j v lc a b];[cbn[RotateRight Value];lia|]].
 cbn[Ordered Value RotateRight Elements];intros[Hl[Hr[Hlk Hkr]]]Hnon.
 rewrite Forall_forall in Hlk;assert(v<k)by(apply Hlk;apply in_or_app;right;left;reflexivity);lia.
Qed.
Lemma move_red_left_value_ge t:Ordered t->Nonempty t=true->Value t<=Value(MoveRedLeft t).
Proof.
 intros Hord Hnon;unfold MoveRedLeft;destruct(andb _ _).
 - rewrite value_flip.
   assert(Hinter:Ordered(WithRight(FlipColors t)(RotateRight(Right(FlipColors t))))).
   { apply with_right_ordered;[apply flip_colors_ordered;exact Hord|apply rotate_right_ordered;apply ordered_right;apply flip_colors_ordered;exact Hord|apply rotate_right_elements]. }
   pose proof(rotate_left_value_ge _ Hinter ltac:(rewrite nonempty_with_right,nonempty_flip;exact Hnon))as H.
   rewrite value_with_right,value_flip in H;exact H.
 - rewrite value_flip;lia.
Qed.
Lemma shift_left_value_ge t:Ordered t->Nonempty t=true->Value t<=Value(ShiftLeft t).
Proof. unfold ShiftLeft;destruct(andb _ _);[apply move_red_left_value_ge|intros;lia]. Qed.
Lemma move_red_right_value_le t:Ordered t->Nonempty t=true->Value(MoveRedRight t)<=Value t.
Proof.
 intros Hord Hnon;unfold MoveRedRight;destruct(andb _ _).
 - rewrite value_flip;pose proof(rotate_right_value_le _ (flip_colors_ordered t Hord) ltac:(rewrite nonempty_flip;exact Hnon))as H;rewrite value_flip in H;exact H.
 - rewrite value_flip;lia.
Qed.
Lemma shift_right_value_le t:Ordered t->Nonempty t=true->Value(ShiftRight t)<=Value t.
Proof. unfold ShiftRight;destruct(andb _ _);[apply move_red_right_value_le|intros;lia]. Qed.
Lemma turn_right_value_le t:Ordered t->Nonempty t=true->Value(TurnRight t)<=Value t.
Proof. unfold TurnRight;destruct(IsRed(Left t));[apply rotate_right_value_le|intros;lia]. Qed.
Lemma turn_right_nonempty t:Nonempty(TurnRight t)=Nonempty t.
Proof. destruct t as[|i k c l r];[reflexivity|destruct l;unfold TurnRight;destruct(IsRed(Left(Node i k c _ r)));reflexivity]. Qed.
Lemma nonempty_right_flip t:Nonempty(Right(FlipColors t))=Nonempty(Right t).
Proof. destruct t;[reflexivity|destruct t1;destruct t2;reflexivity]. Qed.
Lemma move_red_right_keeps_right t:Nonempty(Right t)=true->Nonempty(Right(MoveRedRight t))=true.
Proof.
 destruct t as[|i k c l r];[discriminate|destruct r as[|ri rk rc d e];[discriminate|]].
 intros H;destruct l as[|li lk lc a b];[reflexivity|].
 unfold MoveRedRight;cbn[FlipColors Left Nonempty andb].
 destruct(IsRed a);[rewrite nonempty_right_flip;reflexivity|reflexivity].
Qed.
Lemma shift_right_keeps_right t:Nonempty(Right t)=true->Nonempty(Right(ShiftRight t))=true.
Proof. unfold ShiftRight;destruct(andb _ _);auto using move_red_right_keeps_right. Qed.
Lemma shift_right_empty_right t:Nonempty(Right(ShiftRight t))=false->Nonempty(Right t)=false/\ShiftRight t=t.
Proof.
 intros H;destruct(Nonempty(Right t))eqn:Hn.
 - pose proof(shift_right_keeps_right t Hn);congruence.
 - split;[reflexivity|unfold ShiftRight;rewrite Hn;reflexivity].
Qed.

Print Assumptions with_right_elements.
Print Assumptions with_right_size.
Print Assumptions with_left_elements.
Print Assumptions with_left_size.
Print Assumptions move_red_left_elements.
Print Assumptions move_red_left_size.
Print Assumptions move_red_right_elements.
Print Assumptions move_red_right_size.
Print Assumptions shift_left_elements.
Print Assumptions shift_left_size.
Print Assumptions shift_right_elements.
Print Assumptions shift_right_size.
Print Assumptions turn_right_elements.
Print Assumptions turn_right_size.
Print Assumptions ready_to_delete_elements.
Print Assumptions ready_to_delete_size.
Print Assumptions min_node_nonempty.
Print Assumptions min_node_has_no_left.
Print Assumptions min_node_in.
Print Assumptions min_node_lower_bound.
Print Assumptions balanced_black_height_one.
Print Assumptions balanced_no_left_is_leaf.
Print Assumptions balanced_min_is_leaf.
Print Assumptions ready_to_delete_deletable.
Print Assumptions balanced_black_nonempty_shape.
Print Assumptions balanced_nonempty_above_one.
Print Assumptions ordered_left.
Print Assumptions ordered_right.
Print Assumptions with_right_ordered.
Print Assumptions with_left_ordered.
Print Assumptions move_red_left_ordered.
Print Assumptions move_red_right_ordered.
Print Assumptions shift_left_ordered.
Print Assumptions shift_right_ordered.
Print Assumptions turn_right_ordered.
Print Assumptions ready_to_delete_ordered.
Print Assumptions value_in.
Print Assumptions ordered_right_root.
Print Assumptions min_node_left.
Print Assumptions move_red_left_keeps_left.
Print Assumptions shift_left_keeps_left.
Print Assumptions min_value_same_elements.
Print Assumptions forall_subset.
Print Assumptions value_flip.
Print Assumptions value_with_right.
Print Assumptions nonempty_flip.
Print Assumptions nonempty_with_right.
Print Assumptions rotate_left_value_ge.
Print Assumptions rotate_right_value_le.
Print Assumptions move_red_left_value_ge.
Print Assumptions shift_left_value_ge.
Print Assumptions move_red_right_value_le.
Print Assumptions shift_right_value_le.
Print Assumptions turn_right_value_le.
Print Assumptions turn_right_nonempty.
Print Assumptions nonempty_right_flip.
Print Assumptions move_red_right_keeps_right.
Print Assumptions shift_right_keeps_right.
Print Assumptions shift_right_empty_right.
