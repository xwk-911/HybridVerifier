Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import
  helper_lib array_lemmas search_array_lemmas augment_array search_next.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma seen_vertex right seen r:0<=right->In r(SeenRights right seen)->Vertex right r.
Proof.
  intros Hright Hin;unfold SeenRights in Hin;apply filter_In in Hin;destruct Hin as[Hin Hbit].
  unfold Vertices in Hin;apply in_map_iff in Hin;destruct Hin as[i[Heq Hi]];subst r.
  apply in_seq in Hi;assert(Hbound:(i<Z.to_nat right)%nat)by lia.
  apply Nat2Z.inj_lt in Hbound;rewrite Z2Nat.id in Hbound by exact Hright;unfold Vertex;lia.
Qed.
Lemma zero_length_nil {A}(xs:list A):Zlength xs=0->xs=[].
Proof. rewrite Zlength_correct;destruct xs;[reflexivity|cbn[length];lia]. Qed.
Lemma search_stopped edges total root right old seen parents stack next finished augment:
  0<=right->GraphWF total right edges->Maximum edges root right old->
  SearchState edges root right old seen parents stack next finished augment->
  (stack=[]\/0<=augment)->SearchExit edges root right old parents augment.
Proof.
  intros Hright Hwf Hmax Hstate Hstop.
  destruct(Z_le_gt_dec 0 augment)as[Hsuccess|Hnegative].
  - right;destruct(search_success _ _ _ _ _ _ _ _ _ _ Hstate Hsuccess)as[Hv[Hm[path Hp]]].
    split;[exact Hv|exists path;exact Hp].
  - pose proof(search_flag _ _ _ _ _ _ _ _ _ _ Hstate)as Hflag.
    assert(Haug:augment = -1)by(destruct Hflag as[[Ha Hb]|[Ha Hb]];lia);subst augment.
    assert(Hnil:stack=[])by(destruct Hstop as[Hnil|Hbad];[exact Hnil|lia]);subst stack.
    assert(Hmatched:forall r,In r(SeenRights right seen)->exists x,In(x,r)old).
    { intros r Hin;destruct(search_seen_matched _ _ _ _ _ _ _ _ _ _ Hstate r Hin)as[Hmate|Hbad].
      - exists(Mate old r);apply mate_member;exact Hmate.
      - pose proof(seen_vertex _ _ _ Hright Hin)as Hr;unfold Vertex in Hr;lia. }
    assert(Hclosed:forall x r,Reached root old(SeenRights right seen)x->In(x,r)edges->In r(SeenRights right seen)).
    { intros x r Hx He.
      destruct(search_cover _ _ _ _ _ _ _ _ _ _ Hstate x Hx)as[Hstack|Hdone];[contradiction|].
      pose proof((proj1(Forall_forall _ _)Hwf)(x,r)He)as[Hxvalid Hr].
      exact(search_finished_closed _ _ _ _ _ _ _ _ _ _ Hstate x Hdone r Hr(proj2 Hr)He). }
    left;split;[reflexivity|].
    eapply failed_search_preserves_maximum with(rights:=SeenRights right seen)(reached:=Reached root old(SeenRights right seen));[exact Hmax|].
    eapply reached_closure_certificate;[exact(proj1 Hmax)|exact Hmatched|exact Hclosed].
Qed.

Print Assumptions seen_vertex.
Print Assumptions zero_length_nil.
Print Assumptions search_stopped.
