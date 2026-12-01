Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
Require Import PVbenchAlgoVeri.AlgoVeri.segmenttree_query.rocq.spec_lib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma pool_open nodes start cap: start<cap ->
 Pool nodes start cap = UndefNode nodes start ** Pool nodes (start+1) cap.
Proof.
 intros H. unfold Pool. replace (Z.to_nat(cap-start)) with (S (Z.to_nat(cap-(start+1)))) by
 (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia). reflexivity.
Qed.
Lemma midpoint lo hi:0<=lo ->lo+1<hi ->
 lo<lo+(hi-lo)/2<hi /\lo+(hi-lo)/2=(lo+hi)/2.
Proof.
 intros Hlo Hhi. assert(Hdiv:0<=(hi-lo) mod 2<2) by(apply Z.mod_pos_bound;lia).
 pose proof(Z.div_mod (hi-lo) 2 ltac:(lia)).
 assert(Hsum:(lo+hi)/2=lo+(hi-lo)/2).
 { replace(lo+hi) with((hi-lo)+lo*2) by lia. rewrite Z.div_add by lia. lia. }
 lia.
Qed.
Lemma valid_root t:Valid t ->0<=Low t<High t /\0<=Value t /\t<>Empty.
Proof. destruct t;cbn[Valid Low High Value];intros H;[contradiction|]. repeat split;try tauto;discriminate. Qed.
Lemma view_branch id lo hi v lt rt:lt<>Empty ->rt<>Empty ->
 View(Node id lo hi v lt rt)=View lt++View rt.
Proof. destruct lt,rt;intros;try contradiction;reflexivity. Qed.
Lemma valid_view t:Valid t ->
 (forall k x,In(k,x)(View t)->Low t<=k<High t /\0<=x<=Value t) /\
 (forall k,Low t<=k<High t ->exists x,In(k,x)(View t)) /\
 (exists k,In(k,Value t)(View t)).
Proof.
 induction t as[|id lo hi v lt IHl rt IHr];intros H;[contradiction|].
 cbn[Valid]in H. destruct H as[Hrange [Hv H]].
 destruct lt as[|il ll hl vl ltl ltr],rt as[|ir lr hr vr rtl rtr];try contradiction.
 - cbn[View Low High Value]. split.
   + intros k x[Heq|[]]. inversion Heq;subst;lia.
   + split.
     * intros k Hk. exists v. left. f_equal;lia.
     * exists lo. left. reflexivity.
 - destruct H as[Hvl [Hvr [Hll [Hlh [Hrl [Hrh Hmax]]]]]].
   pose proof(valid_root _ Hvl)as[Hleft _]. pose proof(valid_root _ Hvr)as[Hright _].
   specialize(IHl Hvl). specialize(IHr Hvr).
   destruct IHl as[Hl [Cl [kl Al]]],IHr as[Hr [Cr [kr Ar]]].
   cbn[Low High Value]in *. cbn[View Low High Value]. split.
   + intros k x Hin. apply in_app_iff in Hin. destruct Hin as[Hin|Hin].
     * specialize(Hl k x Hin). pose proof(Z.le_max_l vl vr). lia.
     * specialize(Hr k x Hin). pose proof(Z.le_max_r vl vr). lia.
   + split.
     * intros k Hk. destruct(Z_lt_ge_dec k ((lo+hi)/2)).
       -- destruct(Cl k ltac:(lia))as[x Hx]. exists x. apply in_app_iff. left;assumption.
       -- destruct(Cr k ltac:(lia))as[x Hx]. exists x. apply in_app_iff. right;assumption.
     * destruct(Z_le_gt_dec vl vr).
       -- rewrite Z.max_r in Hmax by lia. subst v. exists kr. apply in_app_iff. right;assumption.
       -- rewrite Z.max_l in Hmax by lia. subst v. exists kl. apply in_app_iff. left;assumption.
Qed.
Lemma query_disjoint t ql qr:Valid t ->(qr<=Low t \/High t<=ql)->QueryResult t ql qr (-2147483648).
Proof.
 intros Hv Hd. pose proof(valid_view t Hv)as[Hb _]. unfold QueryResult. split.
 - intros k x Hin Hk. specialize(Hb k x Hin). lia.
 - left. split;[reflexivity|]. intros k x Hin Hk. specialize(Hb k x Hin). lia.
Qed.
Lemma query_whole t ql qr:Valid t ->ql<=Low t ->High t<=qr->QueryResult t ql qr(Value t).
Proof.
 intros Hv Hql Hqr. pose proof(valid_view t Hv)as[Hb [_ [k Hk]]].
 unfold QueryResult. split.
 - intros j x Hin Hj. specialize(Hb j x Hin). lia.
 - right. split;[pose proof(valid_root t Hv);lia|]. exists k. split;[assumption|]. specialize(Hb k _ Hk). lia.
Qed.
Lemma partial_children t ql qr:Valid t ->Low t<qr ->ql<High t ->
 (Low t<ql \/qr<High t)->Valid(Left t) /\Valid(Right t) /\
 View t=View(Left t)++View(Right t).
Proof.
 destruct t as[|id lo hi v lt rt];intros Hv Hqr Hql Hpartial;[contradiction|].
 cbn[Low High]in *. cbn[Valid]in Hv. destruct Hv as[Hrange [Hvalue Hshape]].
 destruct lt,rt;try contradiction.
 - cbn[Low High]in *. lia.
 - cbn[Left Right]. split;[tauto|]. split;[tauto|reflexivity].
Qed.
Lemma query_join t ql qr x y:Valid t ->Low t<qr ->ql<High t ->(Low t<ql \/qr<High t)->
 QueryResult(Left t)ql qr x ->QueryResult(Right t)ql qr y ->QueryResult t ql qr (Z.max x y).
Proof.
 intros Hv Hqr Hql Hp Hx Hy. pose proof(partial_children _ _ _ Hv Hqr Hql Hp)as[Hl [Hr Hview]].
 unfold QueryResult in *. destruct Hx as[Bx Cx],Hy as[By Cy]. rewrite Hview.
 split.
 - intros k z Hin Hk. apply in_app_iff in Hin. destruct Hin as[Hin|Hin].
   + specialize(Bx k z Hin Hk). pose proof(Z.le_max_l x y). lia.
   + specialize(By k z Hin Hk). pose proof(Z.le_max_r x y). lia.
 - destruct Cx as[[Ex Nx]|[Px[kx[Ax Rx]]]],Cy as[[Ey Ny]|[Py[ky[Ay Ry]]]].
   + subst x y. left. split;[reflexivity|]. intros k z Hin Hk.
     apply in_app_iff in Hin. destruct Hin;[eapply Nx|eapply Ny];eauto.
   + subst x. right. split;[pose proof(Z.le_max_r (-2147483648) y);lia|].
     rewrite Z.max_r by lia. exists ky. split;[apply in_app_iff;right;assumption|assumption].
   + subst y. right. split;[pose proof(Z.le_max_l x (-2147483648));lia|].
     rewrite Z.max_l by lia. exists kx. split;[apply in_app_iff;left;assumption|assumption].
   + right. split;[pose proof(Z.le_max_l x y);lia|]. destruct(Z_le_gt_dec x y).
     * rewrite Z.max_r by lia. exists ky. split;[apply in_app_iff;right;assumption|assumption].
     * rewrite Z.max_l by lia. exists kx. split;[apply in_app_iff;left;assumption|assumption].
Qed.
Lemma query_upstream t ql qr res:Valid t ->Low t<=ql ->ql<qr ->qr<=High t ->QueryResult t ql qr res ->
 0<=res /\(forall k x,In(k,x)(View t)->ql<=k<qr ->x<=res) /\
 exists k,In(k,res)(View t) /\ql<=k<qr.
Proof.
 intros Hv Hl Hrange Hr [Hb [[He Hnone]|Hsome]].
 - pose proof(valid_view t Hv)as[_ [Hcovers _]]. destruct(Hcovers ql ltac:(lia))as[x Hx].
   exfalso. eapply Hnone;[exact Hx|lia].
 - tauto.
Qed.
Definition SourceValidRoot(t:Tree):Prop:=
 (forall k,(exists x,In(k,x)(View t))<->Low t<=k<High t) /\
 (forall k x,In(k,x)(View t)->x<=Value t).
Lemma valid_source_view t:Valid t ->SourceValidRoot t.
Proof.
 intros Hv. pose proof(valid_view t Hv)as[Hb [Hc Ha]]. split.
 - intros k. split;[intros[x Hx];specialize(Hb k x Hx);tauto|exact(Hc k)].
 - intros k x Hx. specialize(Hb k x Hx). lia.
Qed.
Lemma nonneg_sub aa lo hi l h:Nonneg aa lo hi ->lo<=l ->h<=hi ->Nonneg aa l h.
Proof. unfold Nonneg. intros H Hl Hh k Hk. apply H;lia. Qed.
Lemma array_leaf aa id lo hi:0<=lo ->hi=lo+1 ->Nonneg aa lo hi ->
 ArrayTree aa lo hi(Node id lo hi (Znth lo aa 0)Empty Empty).
Proof.
 intros Hlo Hhi Hn. assert(Hv:0<=Znth lo aa 0)by(apply Hn;lia).
 unfold ArrayTree. cbn[Valid Low High View]. split;[repeat split;try lia|]. split;[reflexivity|]. split;[reflexivity|].
 intros k x. split.
 - intros[Heq|[]]. inversion Heq;subst;lia.
 - intros[Hk ->]. left. assert(k=lo)by lia. subst;reflexivity.
Qed.
Lemma array_branch aa id lo hi lt rt:0<=lo ->lo+1<hi ->
 ArrayTree aa lo ((lo+hi)/2) lt ->ArrayTree aa ((lo+hi)/2) hi rt ->
 ArrayTree aa lo hi(Node id lo hi (Z.max(Value lt)(Value rt))lt rt).
Proof.
 intros Hlo Hhi[Hvl[Hll[Hlh Hl]]][Hvr[Hrl[Hrh Hr]]].
 pose proof(valid_root lt Hvl)as[Hlr[Hlv HneL]]. pose proof(valid_root rt Hvr)as[Hrr[Hrv HneR]].
 assert(Hnonneg:0<=Z.max(Value lt)(Value rt))by(pose proof(Z.le_max_l(Value lt)(Value rt));lia).
 assert(Hvalid:Valid(Node id lo hi (Z.max(Value lt)(Value rt))lt rt)).
 { destruct lt,rt;try contradiction. cbn[Valid]. split;[lia|]. split.
   - exact Hnonneg.
   - exact(conj Hvl(conj Hvr(conj Hll(conj Hlh(conj Hrl(conj Hrh eq_refl)))))). }
 unfold ArrayTree. split;[exact Hvalid|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite(view_branch _ _ _ _ _ _ HneL HneR). intros k x. rewrite in_app_iff,Hl,Hr.
 split;[intros[H|H];lia|]. intros[Hk Hx]. destruct(Z_lt_ge_dec k ((lo+hi)/2));[left|right];lia.
Qed.
Lemma heap_open nodes t:Valid t ->
 HeapTree nodes t = “0<=Root t /\Root t<=2147483647” &&
 (Fields nodes (Root t)(Low t)(High t)(Value t)(Root(Left t))(Root(Right t)) **
 HeapTree nodes (Left t) ** HeapTree nodes (Right t)).
Proof. destruct t;intros H;[contradiction|reflexivity]. Qed.
Lemma heap_pack nodes t:Valid t ->0<=Root t<=2147483647 ->
 Fields nodes (Root t)(Low t)(High t)(Value t)(Root(Left t))(Root(Right t)) **
 HeapTree nodes (Left t) ** HeapTree nodes (Right t) |--HeapTree nodes t.
Proof. intros Hv Hr. rewrite(heap_open nodes t Hv). entailer!. Qed.

Fixpoint SourceValid(t:Tree):Prop:=match t with
|Empty=>False
|Node id lo hi v lt rt=>0<=lo<hi /\0<=v /\
 (match lt,rt with
 |Empty,Empty=>hi=lo+1
 |Empty,_=>False|_,Empty=>False
 |_,_=>Low lt=lo /\High lt=(lo+hi)/2 /\Low rt=(lo+hi)/2 /\High rt=hi /\
 SourceValid lt /\SourceValid rt /\v=Z.max(Value lt)(Value rt) end) /\SourceValidRoot t end.
Lemma valid_source t:Valid t->SourceValid t.
Proof.
 induction t as[|id lo hi v lt IHl rt IHr];intros H;[contradiction|].
 pose proof(valid_source_view _ H)as Hview.
 cbn[Valid]in H. destruct H as[Hrange[Hv Hshape]].
 cbn[SourceValid]. split;[assumption|]. split;[assumption|]. split;[|exact Hview].
 destruct lt,rt;try contradiction;[assumption|].
 destruct Hshape as[Hvl[Hvr[Hll[Hlh[Hrl[Hrh Hmax]]]]]].
 exact(conj Hll(conj Hlh(conj Hrl(conj Hrh(conj(IHl Hvl)(conj(IHr Hvr)Hmax)))))).
Qed.
Lemma source_valid t:SourceValid t->Valid t.
Proof.
 induction t as[|id lo hi v lt IHl rt IHr];intros H;[contradiction|].
 cbn[SourceValid]in H. destruct H as[Hrange[Hv[Hshape Hview]]].
 cbn[Valid]. split;[assumption|]. split;[assumption|].
 destruct lt,rt;try contradiction;[assumption|].
 destruct Hshape as[Hll[Hlh[Hrl[Hrh[Hsl[Hsr Hmax]]]]]].
 exact(conj(IHl Hsl)(conj(IHr Hsr)(conj Hll(conj Hlh(conj Hrl(conj Hrh Hmax)))))).
Qed.
Lemma valid_source_equivalence t:Valid t<->SourceValid t.
Proof. split;[apply valid_source|apply source_valid]. Qed.
Lemma valid_view_unique t:Valid t ->forall k x y,In(k,x)(View t)->In(k,y)(View t)->x=y.
Proof.
 induction t as[|id lo hi v lt IHl rt IHr];intros H k x y Hx Hy;[contradiction|].
 cbn[Valid]in H. destruct H as[Hrange[Hv Hshape]].
 destruct lt as[|il ll hl vl ltl ltr],rt as[|ir lr hr vr rtl rtr];try contradiction.
 - cbn[View]in Hx,Hy. destruct Hx as[Ex|[]],Hy as[Ey|[]]. inversion Ex;inversion Ey;subst;reflexivity.
 - destruct Hshape as[Hvl[Hvr[Hll[Hlh[Hrl[Hrh Hmax]]]]]].
   pose proof(valid_view _ Hvl)as[Bl _]. pose proof(valid_view _ Hvr)as[Br _].
   cbn[View]in Hx,Hy. apply in_app_iff in Hx,Hy.
   destruct Hx as[Hx|Hx],Hy as[Hy|Hy].
   + eapply IHl;eauto.
   + specialize(Bl k x Hx). specialize(Br k y Hy). lia.
   + specialize(Br k x Hx). specialize(Bl k y Hy). lia.
   + eapply IHr;eauto.
Qed.
