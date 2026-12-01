Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import
 spec_lib search_model operational array_lemmas search_array_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma minimum_initial n s t values parents queue head:
 0<=n->SearchState n s values parents queue head->Vertex n t->0<=Znth t parents 0->
 MinimumState n s t values parents queue t 9223372036854775807.
Proof.
 intros Hn Hstate Ht Hparent;pose proof Hstate as[Hlen[Hrange[Hforest Hrest]]].
 pose proof(search_parent_visited _ _ _ _ _ _ _ Hn Hstate Ht Hparent)as Hvisited.
 destruct(forest_paths _ _ _ _ _ Hforest t Hvisited)as[path[Hchain Hincl]].
 pose proof(chain_nonempty _ _ _ _ _ Hchain)as Hnot.
 unfold MinimumState;split;[exact Hforest|exists path,0].
 split;[exact Hchain|split].
 - intros u Hu;apply(forest_vertices _ _ _ _ _ Hforest);apply Hincl;exact Hu.
 - split.
   + destruct path;[contradiction|rewrite Zlength_cons;pose proof(Zlength_nonneg path);lia].
   + split.
     * pose proof(chain_head _ _ _ _ _ Hchain)as Hhead;destruct path as[|v path];[contradiction|cbn[hd]in Hhead;change(t=v);symmetry;exact Hhead].
     * destruct path;[contradiction|reflexivity].
Qed.
Lemma augment_initial n s t us vs cs values parents queue value amount:
 OuterState n s t us vs cs values value->Ready n s t values parents queue amount->
 AugmentState n s t us vs cs values parents queue value amount values t.
Proof.
 intros[Hmatrix[Hbounds[net[Hnet[Hres Hdiv]]]]][Hforest[path[Hchain[Hincl Hamount]]]].
 pose proof(chain_nonempty _ _ _ _ _ Hchain)as Hnot.
 unfold AugmentState;split;[exact Hmatrix|exists net,path,0].
 split;[exact Hnet|split;[exact Hres|split;[exact Hdiv|split;[exact Hchain|split;[exact Hincl|split;[exact Hamount|]]]]]].
 split.
 - destruct path;[contradiction|rewrite Zlength_cons;pose proof(Zlength_nonneg path);lia].
 - split.
   + pose proof(chain_head _ _ _ _ _ Hchain)as Hhead;destruct path as[|v path];[contradiction|cbn[hd]in Hhead;change(t=v);symmetry;exact Hhead].
   + destruct path;[contradiction|exact Hres].
Qed.
Print Assumptions minimum_initial.
Print Assumptions augment_initial.
