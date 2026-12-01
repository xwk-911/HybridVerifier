(* Queue/parent semantics of the unchanged breadth-first search.  Parent paths
   are established by discovery, rather than postulated at the successful exit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia Coq.Sorting.Permutation.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib flow_lemmas cut_lemmas augment_lemmas bounds_lemmas bottleneck_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Definition SetParent(parent:Z->Z)(v x:Z):Z->Z:=fun y=>if Z.eq_dec y v then x else parent y.
Inductive BackChain(rho:Network)(parent:Z->Z)(source:Z):Z->list Z->Prop:=
| chain_root:BackChain rho parent source source[source]
| chain_step:forall y x path,BackChain rho parent source x path->~In y path->
    parent y=x->0<rho x y->BackChain rho parent source y(y::path).
Record BFSForest(nodes:list Z)(rho:Network)(source:Z)(parent:Z->Z)(queue:list Z):Prop:={
 forest_nodup:NoDup queue;
 forest_vertices:incl queue nodes;
 forest_source:In source queue;
 forest_parent_seen:forall v,In v queue->In(parent v)nodes;
 forest_parent_unseen:forall v,In v nodes->~In v queue->parent v = -1;
 forest_paths:forall v,In v queue->exists path,BackChain rho parent source v path /\incl path queue
}.
Definition Visited(queue:list Z)(v:Z):bool:=if in_dec Z.eq_dec v queue then true else false.
Definition RowClosed(nodes:list Z)(rho:Network)(queue:list Z)(x:Z):Prop:=
 forall y,In y nodes->0<rho x y->In y queue.

Lemma chain_nodup rho parent source v path:BackChain rho parent source v path->NoDup path.
Proof. induction 1;[constructor;[simpl;tauto|constructor]|constructor;assumption]. Qed.
Lemma chain_head rho parent source v path:BackChain rho parent source v path->hd 0 path=v.
Proof. induction 1;reflexivity. Qed.
Lemma chain_nonempty rho parent source v path:BackChain rho parent source v path->path<>[].
Proof. intro H;inversion H;discriminate. Qed.
Lemma chain_last rho parent source v path:BackChain rho parent source v path->last path 0=source.
Proof.
  induction 1;[reflexivity|].
  pose proof(chain_nonempty _ _ _ _ _ H)as Hnot;destruct path;[contradiction|exact IHBackChain].
Qed.
Lemma chain_parent_ext rho parent parent' source v path:
  BackChain rho parent source v path->(forall y,In y path->parent' y=parent y)->
  BackChain rho parent' source v path.
Proof.
  induction 1;intro Heq;[constructor|].
  eapply chain_step with(x:=x).
  - apply IHBackChain;intros u Hu;apply Heq;simpl;auto.
  - exact H0.
  - rewrite Heq by(simpl;auto);exact H1.
  - exact H2.
Qed.
Lemma chain_positive cap net parent source v path:
  BackChain(Residual cap net)parent source v path->PositiveBackPath cap net 1 path.
Proof.
  induction 1;[exact I|].
  pose proof(chain_head _ _ _ _ _ H)as Hhead;pose proof(chain_nonempty _ _ _ _ _ H)as Hnot.
  destruct path as[|z tail];[contradiction|cbn[hd]in Hhead;subst z].
  split;[lia|exact IHBackChain].
Qed.
Lemma visited_iff queue v:Visited queue v=true<->In v queue.
Proof. unfold Visited;destruct(in_dec Z.eq_dec v queue);intuition congruence. Qed.
Lemma visited_false queue v:Visited queue v=false<->~In v queue.
Proof. unfold Visited;destruct(in_dec Z.eq_dec v queue);intuition congruence. Qed.
Lemma forest_initial_unseen nodes rho source:In source nodes->
  BFSForest nodes rho source(fun v=>if Z.eq_dec v source then source else -1)[source].
Proof.
  intro Hs;constructor.
  - constructor;[simpl;tauto|constructor].
  - intros v[Heq|Hin];[subst v;exact Hs|contradiction].
  - simpl;auto.
  - intros v[Heq|Hin];[subst v;destruct(Z.eq_dec source source);[exact Hs|contradiction]|contradiction].
  - intros v Hv Hnot;destruct(Z.eq_dec v source);[subst v;exfalso;apply Hnot;simpl;auto|reflexivity].
  - intros v[Heq|Hin];[subst v;exists[source];split;[constructor|intros u Hu;exact Hu]|contradiction].
Qed.
Lemma forest_grow nodes rho source parent queue x y:
  BFSForest nodes rho source parent queue->In x queue->In y nodes->~In y queue->0<rho x y->
  BFSForest nodes rho source(SetParent parent y x)(queue++[y]).
Proof.
  intros Hforest Hx Hy Hfresh Hpositive.
  pose proof Hforest as[Hnd Hvalid Hsource Hseen Hunseen Hpaths].
  constructor.
  - eapply Permutation_NoDup;[apply(Permutation_app_comm[y]queue)|constructor;assumption].
  - intros v Hv;apply in_app_iff in Hv;destruct Hv as[Hv|[Heq|Hv]];[apply Hvalid;exact Hv|subst v;exact Hy|contradiction].
  - apply in_or_app;left;exact Hsource.
  - intros v Hv;unfold SetParent;destruct(Z.eq_dec v y)as[->|Hne].
    + apply Hvalid;exact Hx.
    + apply Hseen;apply in_app_iff in Hv;destruct Hv as[Hv|[Heq|Hv]];[exact Hv|congruence|contradiction].
  - intros v Hv Hnot;unfold SetParent;destruct(Z.eq_dec v y)as[->|Hne].
    + exfalso;apply Hnot;apply in_or_app;right;simpl;auto.
    + apply Hunseen;[exact Hv|intro Hin;apply Hnot;apply in_or_app;left;exact Hin].
  - intros v Hv;apply in_app_iff in Hv;destruct Hv as[Hv|[Heq|Hv]];[|subst v|contradiction].
    + destruct(Hpaths v Hv)as[path[Hchain Hincl]];exists path;split.
      * eapply chain_parent_ext;[exact Hchain|].
        intros u Hu;unfold SetParent;destruct(Z.eq_dec u y)as[->|Hne];[exfalso;apply Hfresh;apply Hincl;exact Hu|reflexivity].
      * intros u Hu;apply in_or_app;left;apply Hincl;exact Hu.
    + destruct(Hpaths x Hx)as[path[Hchain Hincl]];exists(y::path);split.
      * eapply chain_step with(x:=x).
        -- eapply chain_parent_ext;[exact Hchain|].
           intros u Hu;unfold SetParent;destruct(Z.eq_dec u y)as[->|Hne];[exfalso;apply Hfresh;apply Hincl;exact Hu|reflexivity].
        -- intro Hin;apply Hfresh;apply Hincl;exact Hin.
        -- unfold SetParent;destruct(Z.eq_dec y y);congruence.
        -- exact Hpositive.
      * intros u[Hu|Hu];[subst u;apply in_or_app;right;simpl;auto|apply in_or_app;left;apply Hincl;exact Hu].
Qed.
Lemma forest_negative_unseen nodes rho source parent queue y:
  (forall v,In v nodes->0<=v)->BFSForest nodes rho source parent queue->parent y<0->~In y queue.
Proof.
  intros Hnonnegative Hforest Hnegative Hin.
  pose proof(forest_parent_seen _ _ _ _ _ Hforest y Hin)as Hparent;pose proof(Hnonnegative _ Hparent);lia.
Qed.
Lemma closed_row_monotone nodes rho queue queue' x:
  incl queue queue'->RowClosed nodes rho queue x->RowClosed nodes rho queue' x.
Proof. intros Hincl Hclosed y Hy Hpositive;apply Hincl;apply Hclosed;assumption. Qed.
Lemma failed_bfs_maximum nodes cap net source sink parent queue:
  NoDup nodes->(forall v,In v nodes->0<=v)->
  (forall x y,In x nodes->In y nodes->0<=cap x y)->
  NetFeasible nodes cap source sink net->BFSForest nodes(Residual cap net)source parent queue->
  parent sink<0->(forall x,In x queue->RowClosed nodes(Residual cap net)queue x)->
  MaximumValue nodes cap source sink(Divergence nodes net source).
Proof.
  intros Hnd Hnonnegative Hcap Hnet Hforest Hsink Hclosed.
  pose proof(forest_source _ _ _ _ _ Hforest)as Hsource.
  eapply closed_cut_maximum with(inside:=Visited queue);[exact Hnd|apply(forest_vertices _ _ _ _ _ Hforest);exact Hsource|exact Hcap|exact Hnet| | |].
  - apply visited_iff;exact Hsource.
  - apply visited_false;eapply forest_negative_unseen;[exact Hnonnegative|exact Hforest|exact Hsink].
  - eapply residual_closed_cut;[exact Hnet|].
    intros x y Hx Hy Hix Hpositive;apply visited_iff;apply visited_iff in Hix;apply Hclosed with(x:=x);assumption.
Qed.
Lemma successful_bfs_path nodes cap net source sink parent queue:
  In sink nodes->BFSForest nodes(Residual cap net)source parent queue->0<=parent sink->
  exists path,NoDup path /\incl path nodes /\hd 0 path=sink /\last path 0=source /\path<>[] /\
    PositiveBackPath cap net 1 path /\BackChain(Residual cap net)parent source sink path.
Proof.
  intros Hsink Hforest Hnonnegative.
  assert(Hvisited:In sink queue).
  { destruct(in_dec Z.eq_dec sink queue);[assumption|].
    pose proof(forest_parent_unseen _ _ _ _ _ Hforest sink Hsink n);lia. }
  destruct(forest_paths _ _ _ _ _ Hforest sink Hvisited)as[path[Hchain Hincl]];exists path.
  split;[apply chain_nodup with(rho:=Residual cap net)(parent:=parent)(source:=source)(v:=sink);exact Hchain|].
  split;[intros u Hu;apply(forest_vertices _ _ _ _ _ Hforest);apply Hincl;exact Hu|].
  split;[eapply chain_head;exact Hchain|split;[eapply chain_last;exact Hchain|]].
  split;[eapply chain_nonempty;exact Hchain|split;[eapply chain_positive;exact Hchain|exact Hchain]].
Qed.

Print Assumptions chain_nodup.
Print Assumptions chain_head.
Print Assumptions chain_nonempty.
Print Assumptions chain_last.
Print Assumptions chain_parent_ext.
Print Assumptions chain_positive.
Print Assumptions visited_iff.
Print Assumptions visited_false.
Print Assumptions forest_initial_unseen.
Print Assumptions forest_grow.
Print Assumptions forest_negative_unseen.
Print Assumptions closed_row_monotone.
Print Assumptions failed_bfs_maximum.
Print Assumptions successful_bfs_path.
