Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import
 spec_lib flow_lemmas cut_lemmas bounds_lemmas search_model operational array_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma parent_unseen_at n i:ParentOf(Unseen n)i = -1.
Proof. unfold ParentOf,Unseen,Znth;apply nth_repeat. Qed.
Lemma parent_updated_same n parents s x:Zlength parents=n->Vertex n s->ParentOf(replace_Znth s x parents)s=x.
Proof. intros Hlen Hs;unfold ParentOf;rewrite Znth_replace_Znth_Same by(unfold Vertex in Hs;lia);reflexivity. Qed.
Lemma parent_updated_other n parents s x v:Zlength parents=n->Vertex n s->Vertex n v->v<>s->
 ParentOf(replace_Znth s x parents)v=ParentOf parents v.
Proof. intros Hlen Hs Hv Hne;unfold ParentOf;rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia);reflexivity. Qed.
Lemma parent_default n parents v:Zlength parents=n->Vertex n v->Znth v parents 0=ParentOf parents v.
Proof. intros Hlen Hv;unfold ParentOf;apply Znth_indep;unfold Vertex in Hv;lia. Qed.
Lemma search_initial n s values:0<n->Vertex n s->
 SearchState n s values(replace_Znth s s(Unseen n))[s]0.
Proof.
 intros Hn Hs;unfold SearchState;split;[rewrite replace_length;apply unseen_length;lia|split].
 - apply forall_replace.
   + unfold Unseen;induction(Z.to_nat n);constructor;auto;lia.
   + unfold Vertex in Hs;lia.
 - split.
   + constructor.
     * constructor;[simpl;tauto|constructor].
     * intros v[Heq|Hin];[subst v;apply vertices_member;[lia|exact Hs]|contradiction].
     * simpl;auto.
     * intros v[Heq|Hin];[subst v|contradiction].
       rewrite parent_updated_same with(n:=n);[apply vertices_member;[lia|exact Hs]|apply unseen_length;lia|exact Hs].
     * intros v Hv Hnot;apply vertices_member in Hv;[|lia].
       rewrite parent_updated_other with(n:=n);[apply parent_unseen_at|apply unseen_length;lia|exact Hs|exact Hv|intro Heq;subst v;apply Hnot;simpl;auto].
     * intros v[Heq|Hin];[subst v|contradiction];exists[s];split;[constructor|intros u Hu;exact Hu].
   + split;[rewrite Zlength_cons,Zlength_nil;lia|intros i Hi;lia].
Qed.
Lemma forest_queue_bound n values s parents queue:
 0<=n->BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue->Zlength queue<=n.
Proof.
 intros Hn Hforest;pose proof(NoDup_incl_length(forest_nodup _ _ _ _ _ Hforest)(forest_vertices _ _ _ _ _ Hforest))as Hlen.
 apply Nat2Z.inj_le in Hlen;rewrite(vertices_length n Hn)in Hlen;rewrite Zlength_correct;exact Hlen.
Qed.
Lemma forest_queue_vertex n values s parents queue i:
 0<=n->BFSForest(Vertices n)(MatrixOf n values)s(ParentOf parents)queue->0<=i<Zlength queue->Vertex n(Znth i queue 0).
Proof.
 intros Hn Hforest Hi;apply vertices_member;[exact Hn|].
 apply(forest_vertices _ _ _ _ _ Hforest);unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma search_queue_vertex n s values parents queue head i:
 0<=n->SearchState n s values parents queue head->0<=i<Zlength queue->Vertex n(Znth i queue 0).
Proof. intros Hn[Hlen[Hrange[Hforest Hrest]]]Hi;eapply forest_queue_vertex;eauto. Qed.
Lemma search_row_start n s values parents queue head:
 SearchState n s values parents queue head->head<Zlength queue->
 RowState n s values parents queue(head+1)(Znth head queue 0)0.
Proof.
 intros Hstate Hroom;pose proof Hstate as[Hlen[Hrange[Hforest[Hbounds Hclosed]]]].
 unfold RowState;replace(head+1-1)with head by lia;split;[exact Hstate|split;[lia|split;[reflexivity|split]]].
 - assert(0<=n).
   { pose proof(Zlength_nonneg parents);lia. }
   lia.
 - intros y Hy Hpositive;lia.
Qed.
Lemma row_finished n s values parents queue head x:
 0<=n->RowState n s values parents queue head x n->SearchState n s values parents queue head.
Proof.
 intros Hn[Hstate[Hhead[Hx[Hupto Hrow]]]].
 destruct Hstate as[Hlen[Hrange[Hforest[Hbounds Hclosed]]]].
 unfold SearchState;split;[exact Hlen|split;[exact Hrange|split;[exact Hforest|split;[lia|]]]].
 intros i Hi;destruct(Z_lt_ge_dec i(head-1))as[Hbefore|Hlast].
 - exact(Hclosed i ltac:(lia)).
 - assert(i=head-1)by lia;subst i;rewrite Hx.
   intros y Hy Hpositive;apply vertices_member in Hy;[apply Hrow;[exact Hy|exact Hpositive]|exact Hn].
Qed.
Lemma search_parent_visited n s values parents queue head y:
 0<=n->SearchState n s values parents queue head->Vertex n y->0<=Znth y parents 0->In y queue.
Proof.
 intros Hn Hstate Hy Hnon;pose proof Hstate as[Hlen[Hrange[Hforest Hrest]]].
 rewrite(parent_default n parents y Hlen Hy)in Hnon.
 destruct(in_dec Z.eq_dec y queue)as[Hin|Hnot];[exact Hin|].
 pose proof(forest_parent_unseen _ _ _ _ _ Hforest y ltac:(apply vertices_member;assumption)Hnot);lia.
Qed.
Lemma row_skip n s values parents queue head x y:
 0<=n->RowState n s values parents queue head x y->Vertex n y->
 (0<=Znth y parents 0\/MatrixOf n values x y<=0)->
 RowState n s values parents queue head x(y+1).
Proof.
 intros Hn[Hstate[Hhead[Hx[Hcursor Hrow]]]]Hy Hskip.
 unfold RowState;split;[exact Hstate|split;[exact Hhead|split;[exact Hx|split]]].
 - unfold Vertex in Hy;lia.
 - intros v Hv Hpositive;destruct(Z_lt_ge_dec v y)as[Hbefore|Hnew].
   + apply Hrow;[lia|exact Hpositive].
   + assert(v=y)by lia;subst v;destruct Hskip as[Hseen|Hnone].
     * eapply search_parent_visited;[exact Hn|exact Hstate|exact Hy|exact Hseen].
     * lia.
Qed.
Lemma forest_parent_ext nodes rho s parent parent' queue:
 BFSForest nodes rho s parent queue->(forall v,In v nodes->parent' v=parent v)->
 BFSForest nodes rho s parent' queue.
Proof.
 intros Hforest Heq;pose proof Hforest as[Hnd Hvertices Hsource Hseen Hunseen Hpaths];constructor;try assumption.
 - intros v Hv;rewrite Heq by(apply Hvertices;exact Hv);apply Hseen;exact Hv.
 - intros v Hv Hnot;rewrite Heq by exact Hv;apply Hunseen;assumption.
 - intros v Hv;destruct(Hpaths v Hv)as[path[Hchain Hincl]];exists path;split;[|exact Hincl].
   eapply chain_parent_ext;[exact Hchain|intros u Hu;apply Heq;apply Hvertices;apply Hincl;exact Hu].
Qed.
Lemma row_discover n s values parents queue head x y:
 0<=n->RowState n s values parents queue head x y->Vertex n y->
 Znth y parents 0<0->0<MatrixOf n values x y->
 PushReady n s values(replace_Znth y x parents)queue head x y /\Zlength queue<n.
Proof.
 intros Hn Hrow Hy Hnegative Hpositive.
 pose proof Hrow as[Hstate[Hhead[Hx[Hupto Hclosed]]]].
 pose proof Hstate as[Hlen[Hrange[Hforest[Hbounds Hrows]]]].
 assert(HxIn:In x queue).
 { rewrite <-Hx;unfold Znth;apply nth_In;rewrite Zlength_correct in Hhead;lia. }
 assert(Hxvalid:Vertex n x).
 { apply vertices_member;[exact Hn|apply(forest_vertices _ _ _ _ _ Hforest);exact HxIn]. }
 assert(Hfresh:~In y queue).
 { eapply forest_negative_unseen;[intros v Hv;apply vertices_member in Hv;[exact(proj1 Hv)|exact Hn]|exact Hforest|].
   rewrite <-parent_default with(n:=n)by assumption;exact Hnegative. }
 assert(Hforest':BFSForest(Vertices n)(MatrixOf n values)s(ParentOf(replace_Znth y x parents))(queue++[y])).
 { eapply forest_parent_ext.
   - eapply forest_grow;[exact Hforest|exact HxIn|apply vertices_member;assumption|exact Hfresh|exact Hpositive].
   - intros v Hv;apply vertices_member in Hv;[|exact Hn].
     unfold SetParent;destruct(Z.eq_dec v y)as[->|Hne].
     + apply parent_updated_same with(n:=n);assumption.
     + apply parent_updated_other with(n:=n);assumption. }
 assert(Hroom:Zlength queue<n).
 { pose proof(forest_queue_bound n values s(replace_Znth y x parents)(queue++[y])Hn Hforest')as Hsize.
   rewrite Zlength_app_cons in Hsize;lia. }
 split;[|exact Hroom].
 unfold PushReady,RowState;split.
 - unfold SearchState;split;[rewrite replace_length;exact Hlen|split].
   + apply forall_replace;[exact Hrange|unfold Vertex in Hxvalid;lia].
   + split;[exact Hforest'|split;[rewrite Zlength_app_cons;lia|]].
     intros i Hi;rewrite app_Znth1 by lia.
     eapply closed_row_monotone;[intros v Hv;apply in_or_app;left;exact Hv|apply Hrows;exact Hi].
 - split;[rewrite Zlength_app_cons;lia|split].
   + rewrite app_Znth1 by lia;exact Hx.
   + split;[unfold Vertex in Hy;lia|].
     intros v Hv Hvp;destruct(Z_lt_ge_dec v y)as[Hbefore|Hnew].
     * apply in_or_app;left;apply Hclosed;[lia|exact Hvp].
     * assert(v=y)by lia;subst v;apply in_or_app;right;simpl;auto.
Qed.
Lemma snapshot_intro n s values parents queue head:
 SearchState n s values parents queue head->0<=head<Zlength queue->SearchSnapshot n s values parents queue.
Proof. intros Hstate Hbounds;exists head;auto. Qed.
Lemma snapshot_witness n s values parents queue:
 0<=n->SearchSnapshot n s values parents queue->
 exists head count,SearchState n s values parents queue head /\0<=head<count /\0<=count<=n /\Vertex n(Znth head queue 0).
Proof.
 intros Hn[head[Hstate Hhead]];exists head,(Zlength queue).
 pose proof Hstate as[Hlen[Hrange[Hforest Hrest]]].
 pose proof(forest_queue_bound _ _ _ _ _ Hn Hforest)as Hbound.
 split;[exact Hstate|split;[exact Hhead|split;[pose proof(Zlength_nonneg queue);lia|]]].
 eapply forest_queue_vertex;[exact Hn|exact Hforest|exact Hhead].
Qed.

Print Assumptions parent_unseen_at.
Print Assumptions parent_updated_same.
Print Assumptions parent_updated_other.
Print Assumptions parent_default.
Print Assumptions search_initial.
Print Assumptions forest_queue_bound.
Print Assumptions forest_queue_vertex.
Print Assumptions search_queue_vertex.
Print Assumptions search_row_start.
Print Assumptions row_finished.
Print Assumptions search_parent_visited.
Print Assumptions row_skip.
Print Assumptions forest_parent_ext.
Print Assumptions row_discover.
Print Assumptions snapshot_intro.
Print Assumptions snapshot_witness.

Lemma chain_network_ext nodes rho rho' parent s v path:
 BackChain rho parent s v path->incl path nodes->
 (forall x y,In x nodes->In y nodes->rho' x y=rho x y)->BackChain rho' parent s v path.
Proof.
 intros Hchain;induction Hchain;intros Hincl Heq;[constructor|].
 eapply chain_step with(x:=x).
 - apply IHHchain;[intros u Hu;apply Hincl;right;exact Hu|exact Heq].
 - exact H.
 - exact H0.
 - rewrite Heq;[exact H1| |apply Hincl;left;reflexivity].
   apply Hincl;right;pose proof(chain_head _ _ _ _ _ Hchain)as Hhead.
   pose proof(chain_nonempty _ _ _ _ _ Hchain)as Hnot.
   destruct path;[contradiction|cbn[hd]in Hhead;left;exact Hhead].
Qed.
Lemma forest_network_ext nodes rho rho' s parent queue:
 BFSForest nodes rho s parent queue->
 (forall x y,In x nodes->In y nodes->rho' x y=rho x y)->BFSForest nodes rho' s parent queue.
Proof.
 intros Hforest Heq;pose proof Hforest as[Hnd Hvalid Hs Hseen Hunseen Hpaths];constructor;try assumption.
 intros v Hv;destruct(Hpaths v Hv)as[path[Hchain Hincl]];exists path;split;[|exact Hincl].
 eapply chain_network_ext;[exact Hchain|intros u Hu;apply Hvalid;apply Hincl;exact Hu|exact Heq].
Qed.
Lemma member_index(xs:list Z)x:In x xs->exists i,0<=i<Zlength xs /\Znth i xs 0=x.
Proof.
 intro Hin;apply In_nth with(d:=0)in Hin;destruct Hin as[k[Hk Hvalue]];exists(Z.of_nat k).
 split;[rewrite Zlength_correct;lia|unfold Znth;rewrite Nat2Z.id;exact Hvalue].
Qed.
Lemma search_failure_answer n s t us vs cs values parents queue head value:
 Inputs n s t us vs cs->OuterState n s t us vs cs values value->
 SearchState n s values parents queue head->head=Zlength queue->Znth t parents 0<0->
 Answer n s t us vs cs value.
Proof.
 intros Hinput[Hmatrix[Hvalue[net[Hnet[[Hlength Hresidual]Hdiv]]]]]Hsearch Hhead Hnegative.
 pose proof Hinput as[Hn[Hs[Ht Hrest]]].
 pose proof Hsearch as[Hparentlen[Hparentrange[Hforest[Hbounds Hclosed]]]].
 assert(Hforest':BFSForest(Vertices n)(Residual(Capacity us vs cs)net)s(ParentOf parents)queue).
 { eapply forest_network_ext;[exact Hforest|].
   intros x y Hx Hy;symmetry;apply Hresidual;apply vertices_member;try lia;assumption. }
 assert(Hparentnegative:ParentOf parents t<0)by(rewrite <-parent_default with(n:=n)by assumption;exact Hnegative).
 assert(Hrows:forall x,In x queue->RowClosed(Vertices n)(Residual(Capacity us vs cs)net)queue x).
 { intros x Hx;destruct(member_index queue x Hx)as[i[Hi Hlookup]].
   pose proof(Hclosed i ltac:(lia))as Hrow;rewrite Hlookup in Hrow.
   intros y Hy Hpositive;apply Hrow;[exact Hy|].
   rewrite Hresidual;[exact Hpositive| |apply vertices_member;[lia|exact Hy]].
   apply vertices_member;[lia|apply(forest_vertices _ _ _ _ _ Hforest);exact Hx]. }
 unfold Answer;rewrite <-Hdiv.
 eapply failed_bfs_maximum;[apply vertices_nodup| | |exact Hnet|exact Hforest'|exact Hparentnegative|exact Hrows].
 - intros v Hv;apply vertices_member in Hv;[exact(proj1 Hv)|lia].
 - intros x y Hx Hy;exact(proj1(inputs_capacity _ _ _ _ _ _ Hinput x y)).
Qed.
Print Assumptions chain_network_ext.
Print Assumptions forest_network_ext.
Print Assumptions member_index.
Print Assumptions search_failure_answer.
