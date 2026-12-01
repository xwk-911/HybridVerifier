Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import
 spec_lib flow_lemmas cut_lemmas augment_lemmas bounds_lemmas bottleneck_lemmas search_model operational array_lemmas search_array_lemmas path_array_lemmas path_index_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma positive_residual_ext cap net cap' net' amount path:
 (forall x y,In x path->In y path->Residual cap net x y=Residual cap' net' x y)->
 PositiveBackPath cap net amount path->PositiveBackPath cap' net' amount path.
Proof.
 induction path as[|y tail IH];intros Heq Hpath;[exact I|].
 destruct tail as[|x tail];[exact I|].
 destruct Hpath as[Hedge Hpath];split.
 - rewrite <-(Heq x y ltac:(simpl;auto)ltac:(simpl;auto));exact Hedge.
 - apply IH;[intros u v Hu Hv;apply Heq;simpl;auto|exact Hpath].
Qed.
Lemma augment_done n s t us vs cs base parents queue value amount current:
 Inputs n s t us vs cs->0<=value->0<=amount->
 AugmentState n s t us vs cs base parents queue value amount current s->
 OuterState n s t us vs cs current(value+amount).
Proof.
 intros Hinput Hvalue_non Hamount_non
  [Hbounds[net[path[k[Hnet[Hbase[Hvalue[Hchain[Hincl[Hamount[Hk[Hcursor Hcurrent]]]]]]]]]]]].
 pose proof Hinput as[Hn[Hs[Ht[Hne Hrest]]]].
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hend:S(Z.to_nat k)=length path).
 { eapply chain_source_index;[exact Hchain|exact Hkn|symmetry;exact Hcursor]. }
 rewrite Hend,firstn_all in Hcurrent.
 assert(Hpositive:PositiveBackPath(Capacity us vs cs)net amount path).
 { rewrite Hamount;apply positive_residual_ext with(cap:=MatrixOf n base)(net:=ZeroNet).
   - intros x y Hx Hy;unfold Residual,ZeroNet;rewrite Z.sub_0_r.
     apply(proj2 Hbase);apply vertices_member;[lia|apply Hincl;exact Hx|lia|apply Hincl;exact Hy].
   - apply bottleneck_limit. }
 assert(Hfeasible:NetFeasible(Vertices n)(Capacity us vs cs)s t(AugmentBack net amount path)).
 { eapply augment_back_feasible;[apply vertices_nodup|exact Hnet|exact Hamount_non|apply(chain_nodup _ _ _ _ _ Hchain)|exact Hincl|apply(chain_head _ _ _ _ _ Hchain)|apply(chain_last _ _ _ _ _ Hchain)|apply(chain_nonempty _ _ _ _ _ Hchain)|exact Hpositive]. }
 assert(Hnewvalue:Divergence(Vertices n)(AugmentBack net amount path)s=value+amount).
 { rewrite augment_back_value with(t:=t);[rewrite Hvalue;reflexivity|apply vertices_nodup|exact Hincl|apply(chain_head _ _ _ _ _ Hchain)|apply(chain_last _ _ _ _ _ Hchain)|apply(chain_nonempty _ _ _ _ _ Hchain)|exact Hne]. }
 unfold OuterState;split;[exact Hbounds|split].
 - pose proof(input_value_upper n s t us vs cs(AugmentBack net amount path)Hinput Hfeasible);lia.
 - exists(AugmentBack net amount path);auto.
Qed.

Print Assumptions positive_residual_ext.
Print Assumptions augment_done.

Lemma augment_back_snoc net amount(xs:list Z)next:xs<>[]->
 AugmentBack net amount(xs++[next])=Push(AugmentBack net amount xs)next(last xs 0)amount.
Proof.
 revert net;induction xs as[|y tail IH];intros net Hnot;[contradiction|].
 destruct tail as[|x tail];[reflexivity|].
 change(AugmentBack(Push net x y amount)amount((x::tail)++[next])=
 Push(AugmentBack(Push net x y amount)amount(x::tail))next(last(x::tail)0)amount).
 apply IH;discriminate.
Qed.
Lemma positive_firstn cap net amount path k:
 PositiveBackPath cap net amount path->PositiveBackPath cap net amount(firstn k path).
Proof.
 revert path;induction k as[|k IH];intros path Hp;[exact I|].
 destruct path as[|y tail];[exact I|];destruct k as[|k];[exact I|].
 destruct tail as[|x tail];[exact I|].
 destruct Hp as[Hedge Htail];split;[exact Hedge|apply IH;exact Htail].
Qed.
Lemma positive_index cap net amount path k:
 PositiveBackPath cap net amount path->(S k<length path)%nat->
 amount<=Residual cap net(nth(S k)path 0)(nth k path 0).
Proof.
 revert path;induction k as[|k IH];intros path Hp Hk;
 destruct path as[|y tail];[cbn[length]in Hk;lia| |cbn[length]in Hk;lia|].
 - destruct tail;[cbn[length]in Hk;lia|exact(proj1 Hp)].
 - destruct tail as[|x tail];[cbn[length]in Hk;lia|].
   change(amount<=Residual cap net(nth(S k)(x::tail)0)(nth k(x::tail)0)).
   apply IH;[exact(proj2 Hp)|cbn[length]in *;lia].
Qed.
Lemma augment_away net amount path u v:
 (~In u path\/~In v path)->AugmentBack net amount path u v=net u v.
Proof.
 revert net;induction path as[|y tail IH];intros net Haway;[reflexivity|].
 destruct tail as[|x tail];[reflexivity|].
 change(AugmentBack(Push net x y amount)amount(x::tail)u v=net u v).
 rewrite IH.
 - apply push_away;destruct Haway as[Hu|Hv];[left|right|left|right];intro Heq;subst;simpl in *;tauto.
 - destruct Haway as[Hu|Hv];[left|right];intro Hin;[apply Hu|apply Hv];simpl;auto.
Qed.
Lemma residual_array_bounds n s t us vs cs net values:
 Inputs n s t us vs cs->Admissible(Vertices n)(Capacity us vs cs)net->
 ResidualArray n(Capacity us vs cs)net values->MatrixBounds n values.
Proof.
 intros Hinput Hnet[Hlen Hres];pose proof Hinput as[Hn Hrest];split;[exact Hlen|].
 apply Forall_forall;intros c Hin;destruct(member_index values c Hin)as[i[Hi Hc]].
 assert(Hx:Vertex n(i/n)).
 { unfold Vertex;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 assert(Hy:Vertex n(i mod n)).
 { unfold Vertex;apply Z.mod_pos_bound;lia. }
 assert(Hi_eq:i=(i/n)*n+i mod n)by(pose proof(Z.div_mod i n ltac:(lia));nia).
 pose proof(Hres(i/n)(i mod n)Hx Hy)as Heq.
 unfold MatrixOf in Heq;rewrite <-Hi_eq,Hc in Heq;rewrite Heq.
 eapply input_residual_bounds;eauto.
Qed.
Definition PairStore n values x y amount:=
 replace_Znth(y*n+x)(MatrixOf n values y x+amount)
  (replace_Znth(x*n+y)(MatrixOf n values x y-amount)values).
Lemma matrix_replace_same n values x y z:
 Zlength values=n*n->Vertex n x->Vertex n y->
 MatrixOf n(replace_Znth(x*n+y)z values)x y=z.
Proof. intros Hlen Hx Hy;unfold MatrixOf;rewrite Znth_replace_Znth_Same;[reflexivity|rewrite Hlen;apply matrix_index;assumption]. Qed.
Lemma matrix_replace_other n values x y z u v:
 Zlength values=n*n->Vertex n x->Vertex n y->Vertex n u->Vertex n v->
 (u<>x\/v<>y)->MatrixOf n(replace_Znth(x*n+y)z values)u v=MatrixOf n values u v.
Proof.
 intros Hlen Hx Hy Hu Hv Hne;unfold MatrixOf;rewrite Znth_replace_Znth_Diff.
 - reflexivity.
 - rewrite Hlen;apply matrix_index;assumption.
 - rewrite Hlen;apply matrix_index;assumption.
 - intro Heq;symmetry in Heq;apply(matrix_index_injective n u v x y Hu Hv Hx Hy)in Heq;tauto.
Qed.
Lemma residual_pair_store n cap net values x y amount:
 ResidualArray n cap net values->Vertex n x->Vertex n y->x<>y->
 ResidualArray n cap(Push net x y amount)(PairStore n values x y amount).
Proof.
 intros[Hlen Hres]Hx Hy Hne;split;[unfold PairStore;rewrite !replace_length;exact Hlen|].
 intros u v Hu Hv;unfold PairStore.
 destruct(Z.eq_dec u x)as[->|Hux];destruct(Z.eq_dec v y)as[->|Hvy].
 - rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
   rewrite matrix_replace_same by assumption.
   rewrite Hres by assumption;unfold Residual;rewrite push_forward by exact Hne;lia.
 - destruct(Z.eq_dec x y)as[Heq|Hxy];[contradiction|].
   rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
   rewrite matrix_replace_other by (intuition congruence).
   rewrite Hres by assumption;unfold Residual;rewrite push_away by (intuition congruence);reflexivity.
 - rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
   rewrite matrix_replace_other by (intuition congruence).
   rewrite Hres by assumption;unfold Residual;rewrite push_away by (intuition congruence);reflexivity.
 - destruct(Z.eq_dec u y)as[->|Huy];destruct(Z.eq_dec v x)as[->|Hvx].
   + rewrite matrix_replace_same by(rewrite ?replace_length;intuition congruence).
     rewrite Hres by assumption;unfold Residual;rewrite push_reverse by exact Hne;lia.
   + rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
     rewrite matrix_replace_other by (intuition congruence).
     rewrite Hres by assumption;unfold Residual;rewrite push_away by (intuition congruence);reflexivity.
   + rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
     rewrite matrix_replace_other by (intuition congruence).
     rewrite Hres by assumption;unfold Residual;rewrite push_away by (intuition congruence);reflexivity.
   + rewrite matrix_replace_other by(rewrite ?replace_length;intuition congruence).
     rewrite matrix_replace_other by (intuition congruence).
     rewrite Hres by assumption;unfold Residual;rewrite push_away by (intuition congruence);reflexivity.
Qed.
Print Assumptions augment_back_snoc.
Print Assumptions positive_firstn.
Print Assumptions positive_index.
Print Assumptions augment_away.
Print Assumptions residual_array_bounds.
Print Assumptions matrix_replace_same.
Print Assumptions matrix_replace_other.
Print Assumptions residual_pair_store.

Lemma firstn_incl {A}(xs:list A)k:incl(firstn k xs)xs.
Proof.
 revert xs;induction k;intros xs x Hin;[contradiction|].
 destruct xs;[contradiction|];destruct Hin as[Heq|Hin];[left;exact Heq|right;apply IHk;exact Hin].
Qed.
Lemma firstn_nodup {A}(xs:list A)k:NoDup xs->NoDup(firstn k xs).
Proof.
 revert xs;induction k;intros xs Hnd;[constructor|].
 destruct xs as[|x xs];[constructor|];inversion Hnd;subst;constructor.
 - intro Hin;apply H1;exact(firstn_incl _ _ _ Hin).
 - apply IHk;assumption.
Qed.
Lemma augment_step n s t us vs cs base parents queue value amount current cursor:
 Inputs n s t us vs cs->0<=amount->cursor<>s->
 AugmentState n s t us vs cs base parents queue value amount current cursor->
 AugmentState n s t us vs cs base parents queue value amount
  (PairStore n current(ParentOf parents cursor)cursor amount)(ParentOf parents cursor).
Proof.
 intros Hinput Hnon Hne Hstate.
 pose proof Hinput as[Hn Hrest].
 destruct(augment_cursor n s t us vs cs base parents queue value amount current cursor ltac:(lia)Hstate Hne)as[Hcursor_valid[Hparent_valid Hparent_ne]].
 destruct Hstate as[Hbounds[net[path[k[Hnet[Hbase[Hvalue[Hchain[Hincl[Hamount[Hk[Hcursor Hcurrent]]]]]]]]]]]].
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hhere:cursor=nth(Z.to_nat k)path 0)by exact Hcursor.
 pose proof(chain_next_exists _ _ _ _ _ Hchain(Z.to_nat k)Hkn ltac:(rewrite <-Hhere;exact Hne))as Hnext.
 destruct(chain_adjacent _ _ _ _ _ Hchain(Z.to_nat k)Hnext)as[Hparent[Hpositive Hneq]].
 rewrite <-Hhere in Hparent.
 assert(Hpositive_full:PositiveBackPath(Capacity us vs cs)net amount path).
 { rewrite Hamount;apply positive_residual_ext with(cap:=MatrixOf n base)(net:=ZeroNet).
   - intros x y Hx Hy;unfold Residual,ZeroNet;rewrite Z.sub_0_r.
     apply(proj2 Hbase);apply vertices_member;[lia|apply Hincl;exact Hx|lia|apply Hincl;exact Hy].
   - apply bottleneck_limit. }
 assert(Hsucc:Z.to_nat(k+1)=S(Z.to_nat k))by lia.
 assert(Hnewnet:AugmentBack net amount(firstn(S(Z.to_nat(k+1)))path)=
  Push(AugmentBack net amount(firstn(S(Z.to_nat k))path))(ParentOf parents cursor)cursor amount).
 { rewrite Hsucc,firstn_snoc by exact Hnext.
   rewrite augment_back_snoc by(apply firstn_nonempty;apply(chain_nonempty _ _ _ _ _ Hchain)).
   rewrite firstn_last by exact Hkn;rewrite <-Hparent,<-Hhere;reflexivity. }
 assert(Hnewarray:ResidualArray n(Capacity us vs cs)
   (AugmentBack net amount(firstn(S(Z.to_nat(k+1)))path))
   (PairStore n current(ParentOf parents cursor)cursor amount)).
 { rewrite Hnewnet;apply residual_pair_store;assumption. }
 assert(Hadmissible:Admissible(Vertices n)(Capacity us vs cs)
   (AugmentBack net amount(firstn(S(Z.to_nat(k+1)))path))).
 { apply augment_back_admissible.
   - exact(conj(proj1 Hnet)(proj1(proj2 Hnet))).
   - exact Hnon.
   - apply firstn_nodup;apply(chain_nodup _ _ _ _ _ Hchain).
   - intros x Hx;apply Hincl;exact(firstn_incl _ _ _ Hx).
   - apply positive_firstn;exact Hpositive_full. }
 unfold AugmentState;split.
 - eapply residual_array_bounds;eauto.
 - exists net,path,(k+1);split;[exact Hnet|split;[exact Hbase|split;[exact Hvalue|split;[exact Hchain|split;[exact Hincl|split;[exact Hamount|split]]]]]].
   + rewrite Zlength_correct;lia.
   + split;[unfold Znth;rewrite Hsucc;exact Hparent|exact Hnewarray].
Qed.
Lemma half_step n s t us vs cs base parents queue value amount current cursor:
 Inputs n s t us vs cs->0<=amount->cursor<>s->
 HalfState n s t us vs cs base parents queue value amount current cursor->
 AugmentState n s t us vs cs base parents queue value amount
  (replace_Znth(cursor*n+ParentOf parents cursor)
    (MatrixOf n current cursor(ParentOf parents cursor)+amount)current)(ParentOf parents cursor).
Proof.
 intros Hinput Hnon Hne[before[Hstate Hcurrent]];subst current.
 pose proof Hinput as[Hn Hrest].
 destruct(augment_cursor n s t us vs cs base parents queue value amount before cursor ltac:(lia)Hstate Hne)as[Hy[Hx Hxy]].
 pose proof(proj1(proj1 Hstate))as Hlen.
 change(AugmentState n s t us vs cs base parents queue value amount
  (replace_Znth(cursor*n+ParentOf parents cursor)
   (MatrixOf n(replace_Znth(ParentOf parents cursor*n+cursor)
    (MatrixOf n before(ParentOf parents cursor)cursor-amount)before)cursor(ParentOf parents cursor)+amount)
   (replace_Znth(ParentOf parents cursor*n+cursor)
    (MatrixOf n before(ParentOf parents cursor)cursor-amount)before))(ParentOf parents cursor)).
 rewrite matrix_replace_other by (intuition congruence).
 apply augment_step;assumption.
Qed.
Print Assumptions firstn_nodup.
Print Assumptions augment_step.
Print Assumptions half_step.

Print Assumptions firstn_incl.
