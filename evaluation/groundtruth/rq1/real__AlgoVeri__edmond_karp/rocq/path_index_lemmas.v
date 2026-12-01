Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import
 spec_lib flow_lemmas cut_lemmas augment_lemmas bounds_lemmas bottleneck_lemmas search_model operational array_lemmas search_array_lemmas path_array_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma chain_source_member rho parent s v path:BackChain rho parent s v path->In s path.
Proof. induction 1;[simpl;auto|right;exact IHBackChain]. Qed.
Lemma chain_source_index rho parent s v path:
 BackChain rho parent s v path->forall k,(k<length path)%nat->nth k path 0=s->S k=length path.
Proof.
 intros Hchain;induction Hchain;intros k Hk Heq.
 - destruct k;[reflexivity|cbn[length]in Hk;lia].
 - destruct k as[|k].
   + cbn[nth]in Heq;subst y;exfalso;apply H;apply(chain_source_member _ _ _ _ _ Hchain).
   + cbn[nth]in Heq;cbn[length]in *;pose proof(IHHchain k ltac:(lia)Heq);lia.
Qed.
Lemma chain_next_exists rho parent s v path:
 BackChain rho parent s v path->forall k,(k<length path)%nat->nth k path 0<>s->(S k<length path)%nat.
Proof.
 intros Hchain;induction Hchain;intros k Hk Hne.
 - destruct k;[cbn[nth]in Hne;contradiction|cbn[length]in Hk;lia].
 - destruct k as[|k].
   + pose proof(chain_nonempty _ _ _ _ _ Hchain)as Hnot;destruct path;[contradiction|cbn[length];lia].
   + cbn[nth]in Hne;cbn[length]in *;pose proof(IHHchain k ltac:(lia)Hne);lia.
Qed.
Lemma chain_adjacent rho parent s v path:
 BackChain rho parent s v path->forall k,(S k<length path)%nat->
 parent(nth k path 0)=nth(S k)path 0 /\0<rho(nth(S k)path 0)(nth k path 0) /\nth k path 0<>nth(S k)path 0.
Proof.
 intros Hchain;induction Hchain;intros k Hk;[cbn[length]in Hk;lia|].
 destruct k as[|k].
 - pose proof(chain_head _ _ _ _ _ Hchain)as Hhead.
   pose proof(chain_nonempty _ _ _ _ _ Hchain)as Hnot.
   destruct path as[|z tail];[contradiction|cbn[hd]in Hhead].
   cbn[nth];rewrite Hhead;split;[exact H0|split;[exact H1|]].
   intro Heq;apply H;left;rewrite Hhead;congruence.
 - cbn[nth];apply IHHchain;cbn[length]in Hk;lia.
Qed.
Lemma firstn_last(xs:list Z)k:(k<length xs)%nat->last(firstn(S k)xs)0=nth k xs 0.
Proof. intro Hk;rewrite firstn_snoc by exact Hk;rewrite last_last;reflexivity. Qed.
Lemma firstn_nonempty(xs:list Z)k:xs<>[]->firstn(S k)xs<>[].
Proof. destruct xs;intros H;[contradiction|discriminate]. Qed.
Lemma scan_minimum_snoc cap net(xs:list Z)next initial:xs<>[]->
 ScanMinimum cap net initial(xs++[next])=
 Z.min(ScanMinimum cap net initial xs)(Residual cap net next(last xs 0)).
Proof.
 revert initial;induction xs as[|y tail IH];intros initial Hnot;[contradiction|].
 destruct tail as[|x tail];[reflexivity|].
 change(ScanMinimum cap net(Z.min initial(Residual cap net x y))((x::tail)++[next])=
  Z.min(ScanMinimum cap net(Z.min initial(Residual cap net x y))(x::tail))(Residual cap net next(last(x::tail)0))).
 apply IH;discriminate.
Qed.
Lemma minimum_cursor n s t values parents queue cursor amount:
 0<=n->MinimumState n s t values parents queue cursor amount->cursor<>s->
 Vertex n cursor /\Vertex n(ParentOf parents cursor) /\ParentOf parents cursor<>cursor /\0<MatrixOf n values(ParentOf parents cursor)cursor.
Proof.
 intros Hn[Hforest[path[k[Hchain[Hincl[Hk[Hcursor Hamount]]]]]]]Hne.
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hcurrent:cursor=nth(Z.to_nat k)path 0)by exact Hcursor.
 pose proof(chain_next_exists _ _ _ _ _ Hchain(Z.to_nat k)Hkn ltac:(rewrite <-Hcurrent;exact Hne))as Hnext.
 destruct(chain_adjacent _ _ _ _ _ Hchain(Z.to_nat k)Hnext)as[Hparent[Hpositive Hneq]].
 rewrite <-Hcurrent in Hparent,Hpositive,Hneq.
 rewrite Hparent;split.
 - apply vertices_member;[exact Hn|apply Hincl;rewrite Hcurrent;apply nth_In;exact Hkn].
 - split;[apply vertices_member;[exact Hn|apply Hincl;apply nth_In;lia]|split;[congruence|exact Hpositive]].
Qed.
Lemma minimum_step n s t values parents queue cursor amount:
 MinimumState n s t values parents queue cursor amount->cursor<>s->
 MinimumState n s t values parents queue(ParentOf parents cursor)
   (Z.min amount(MatrixOf n values(ParentOf parents cursor)cursor)).
Proof.
 intros[Hforest[path[k[Hchain[Hincl[Hk[Hcursor Hamount]]]]]]]Hne.
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hcurrent:cursor=nth(Z.to_nat k)path 0)by exact Hcursor.
 pose proof(chain_next_exists _ _ _ _ _ Hchain(Z.to_nat k)Hkn ltac:(rewrite <-Hcurrent;exact Hne))as Hnext.
 destruct(chain_adjacent _ _ _ _ _ Hchain(Z.to_nat k)Hnext)as[Hparent[Hpositive Hneq]].
 rewrite <-Hcurrent in Hparent.
 unfold MinimumState;split;[exact Hforest|exists path,(k+1)].
 split;[exact Hchain|split;[exact Hincl|split]].
 - rewrite Zlength_correct;lia.
 - assert(Hsucc:Z.to_nat(k+1)=S(Z.to_nat k))by lia.
   split;[unfold Znth;rewrite Hsucc;exact Hparent|].
   rewrite Hsucc,firstn_snoc by exact Hnext.
   rewrite scan_minimum_snoc by(apply firstn_nonempty;apply(chain_nonempty _ _ _ _ _ Hchain)).
   rewrite firstn_last by exact Hkn.
   rewrite <-Hamount,<-Hcurrent,<-Hparent.
   unfold Residual,ZeroNet;rewrite Z.sub_0_r;reflexivity.
Qed.
Lemma minimum_done n s t values parents queue amount:
 0<=n->s<>t->MatrixBounds n values->MinimumState n s t values parents queue s amount->
 Ready n s t values parents queue amount /\1<=amount<=200000.
Proof.
 intros Hn Hne[Hlength Hbounds][Hforest[path[k[Hchain[Hincl[Hk[Hcursor Hamount]]]]]]].
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hindex:S(Z.to_nat k)=length path).
 { eapply chain_source_index;[exact Hchain|exact Hkn|symmetry;exact Hcursor]. }
 rewrite Hindex,firstn_all,native_minimum_is_bottleneck in Hamount.
 assert(Hpositive:PositiveBackPath(MatrixOf n values)ZeroNet 1 path).
 { apply chain_positive with(parent:=ParentOf parents)(source:=s)(v:=t).
   eapply chain_network_ext;[exact Hchain|exact Hincl|intros x y Hx Hy;unfold Residual,ZeroNet;lia]. }
 split;[split;[exact Hforest|exists path;auto]|split].
 - rewrite Hamount;apply bottleneck_positive;exact Hpositive.
 - destruct(positive_back_nonempty s t path(chain_head _ _ _ _ _ Hchain)(chain_last _ _ _ _ _ Hchain)Hne(chain_nonempty _ _ _ _ _ Hchain))as[y[x[tail Heq]]];subst path.
   assert(Hx:Vertex n x)by(apply vertices_member;[exact Hn|apply Hincl;simpl;auto]).
   assert(Hy:Vertex n y)by(apply vertices_member;[exact Hn|apply Hincl;simpl;auto]).
   pose proof(forall_nth _ _ (x*n+y)0 Hbounds ltac:(rewrite Hlength;apply matrix_index;assumption))as Hedge;cbv beta in Hedge.
   rewrite Hamount;change(Z.min(Residual(MatrixOf n values)ZeroNet x y)(Bottleneck(MatrixOf n values)ZeroNet(x::tail))<=200000).
   pose proof(Z.le_min_l(Residual(MatrixOf n values)ZeroNet x y)(Bottleneck(MatrixOf n values)ZeroNet(x::tail))).
   unfold Residual,ZeroNet,MatrixOf in *;lia.
Qed.

Print Assumptions chain_source_member.
Print Assumptions chain_source_index.
Print Assumptions chain_next_exists.
Print Assumptions chain_adjacent.
Print Assumptions firstn_last.
Print Assumptions firstn_nonempty.
Print Assumptions scan_minimum_snoc.
Print Assumptions minimum_cursor.
Print Assumptions minimum_step.
Print Assumptions minimum_done.

Lemma forest_parent_range n s values parents queue:
 0<=n->Zlength parents=n->BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue->
 Forall(fun p=>-1<=p<n)parents.
Proof.
 intros Hn Hlen Hforest;apply Forall_forall;intros p Hin.
 destruct(member_index parents p Hin)as[i[Hi Hvalue]].
 assert(Hvi:Vertex n i)by(unfold Vertex;lia).
 pose proof(parent_default n parents i Hlen Hvi)as Heq;rewrite Hvalue in Heq.
 destruct(in_dec Z.eq_dec i queue)as[Hseen|Hunseen].
 - pose proof(forest_parent_seen _ _ _ _ _ Hforest i Hseen)as Hp.
   apply vertices_member in Hp;[unfold Vertex in Hp;lia|exact Hn].
 - pose proof(forest_parent_unseen _ _ _ _ _ Hforest i ltac:(apply vertices_member;assumption)Hunseen);lia.
Qed.
Lemma forest_search_zero n s values parents queue:
 0<=n->Zlength parents=n->BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue->
 SearchState n s values parents queue 0.
Proof.
 intros Hn Hlen Hforest;unfold SearchState;split;[exact Hlen|split].
 - eapply forest_parent_range;eauto.
 - split;[exact Hforest|split;[pose proof(Zlength_nonneg queue);lia|intros i Hi;lia]].
Qed.
Lemma minimum_sink_parent n s t values parents queue cursor amount:
 0<=n->MinimumState n s t values parents queue cursor amount->Vertex n t->
 0<=ParentOf parents t.
Proof.
 intros Hn[Hforest[path[k[Hchain[Hincl Hrest]]]]]Ht.
 assert(Hseen:In t queue).
 { destruct(in_dec Z.eq_dec t queue)as[Hseen|Hnot];[exact Hseen|].
   pose proof(forest_parent_unseen _ _ _ _ _ Hforest t ltac:(apply vertices_member;assumption)Hnot)as Hunseen.
   destruct Hchain.
   - pose proof(forest_source _ _ _ _ _ Hforest);contradiction.
   -      (* Parent of a non-root head is the next path vertex. *)
     assert(Hx:In x(Vertices n)).
     { apply Hincl;right;rewrite <-(chain_head _ _ _ _ _ Hchain).
       destruct path;[pose proof(chain_nonempty _ _ _ _ _ Hchain);contradiction|simpl;auto]. }
     apply vertices_member in Hx;[unfold Vertex in Hx;lia|exact Hn]. }
 pose proof(forest_parent_seen _ _ _ _ _ Hforest t Hseen)as Hp.
 apply vertices_member in Hp;[unfold Vertex in Hp;lia|exact Hn].
Qed.
Lemma augment_cursor n s t us vs cs base parents queue value amount current cursor:
 0<=n->AugmentState n s t us vs cs base parents queue value amount current cursor->cursor<>s->
 Vertex n cursor /\Vertex n(ParentOf parents cursor) /\ParentOf parents cursor<>cursor.
Proof.
 intros Hn[Hbounds[net[path[k[Hnet[Hbase[Hvalue[Hchain[Hincl[Hamount[Hk[Hcursor Hcurrent]]]]]]]]]]]]Hne.
 assert(Hkn:(Z.to_nat k<length path)%nat)by(rewrite Zlength_correct in Hk;lia).
 assert(Hhere:cursor=nth(Z.to_nat k)path 0)by exact Hcursor.
 pose proof(chain_next_exists _ _ _ _ _ Hchain(Z.to_nat k)Hkn ltac:(rewrite <-Hhere;exact Hne))as Hnext.
 destruct(chain_adjacent _ _ _ _ _ Hchain(Z.to_nat k)Hnext)as[Hparent[Hpositive Hneq]].
 rewrite <-Hhere in Hparent,Hneq;rewrite Hparent.
 split;[apply vertices_member;[exact Hn|apply Hincl;rewrite Hhere;apply nth_In;exact Hkn]|split].
 - apply vertices_member;[exact Hn|apply Hincl;apply nth_In;lia].
 - congruence.
Qed.
Print Assumptions forest_parent_range.
Print Assumptions forest_search_zero.
Print Assumptions minimum_sink_parent.
Print Assumptions augment_cursor.
