Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia Coq.Sorting.Permutation.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import
  helper_lib array_lemmas search_array_lemmas augment_array search_next search_finish search_pop.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma seen_zero_absent right seen r:Znth r seen 0=0->~In r(SeenRights right seen).
Proof.
  intros Hz Hin;unfold SeenRights in Hin;apply filter_In in Hin;destruct Hin as[Hin Hbit].
  apply Z.eqb_eq in Hbit;lia.
Qed.
Lemma seen_store_members right seen r s:Zlength seen=right->Vertex right r->
  (In s(SeenRights right(replace_Znth r 1 seen))<->s=r\/In s(SeenRights right seen)).
Proof.
  intros Hlength Hr;split.
  - intros Hin;destruct(Z.eq_dec s r)as[Heq|Hne];[left;exact Heq|right].
    pose proof(seen_vertex right(replace_Znth r 1 seen)s ltac:(unfold Vertex in Hr;lia)Hin)as Hs.
    unfold SeenRights in *;apply filter_In in Hin;destruct Hin as[Hin Hbit].
    apply filter_In;split;[exact Hin|].
    rewrite Znth_replace_Znth_Diff in Hbit by(unfold Vertex in *;lia);exact Hbit.
  - intros[Heq|Hin].
    + subst s;apply seen_present;[exact Hr|rewrite Znth_replace_Znth_Same by(unfold Vertex in Hr;lia);reflexivity].
    + destruct(Z.eq_dec s r)as[Heq|Hne].
      * subst s;apply seen_present;[exact Hr|rewrite Znth_replace_Znth_Same by(unfold Vertex in Hr;lia);reflexivity].
      * pose proof(seen_vertex right seen s ltac:(unfold Vertex in Hr;lia)Hin)as Hs.
        unfold SeenRights in *;apply filter_In in Hin;destruct Hin as[Hin Hbit].
        apply filter_In;split;[exact Hin|].
        rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia);exact Hbit.
Qed.
Lemma seen_store_incl right seen r:Zlength seen=right->Vertex right r->
  incl(SeenRights right seen)(SeenRights right(replace_Znth r 1 seen)).
Proof. intros Hlen Hr s Hin;apply seen_store_members;[exact Hlen|exact Hr|right;exact Hin]. Qed.
Lemma reached_discover root right old seen r y:Zlength seen=right->Vertex right r->
  (Reached root old(SeenRights right(replace_Znth r 1 seen))y<->
   Reached root old(SeenRights right seen)y\/In(y,r)old).
Proof.
  intros Hlen Hr;split.
  - intros[Hy|[s[Hs He]]];[left;left;exact Hy|].
    apply(seen_store_members right seen r s Hlen Hr)in Hs.
    destruct Hs as[->|Hs];[right;exact He|left;right;exists s;auto].
  - intros[Hy|He].
    + eapply reached_monotone;[apply seen_store_incl;assumption|exact Hy].
    + right;exists r;split;[apply seen_store_members;[exact Hlen|exact Hr|left;reflexivity]|exact He].
Qed.
Lemma parent_path_preserve right seen parents path r x:
  Zlength parents=right->Vertex right r->~In r(SeenRights right seen)->
  incl(map snd path)(SeenRights right seen)->ParentPath parents path->
  ParentPath(replace_Znth r x parents)path.
Proof.
  intros Hlen Hr Hnew Hseen Hpath;apply Forall_forall;intros[y s]Hin;cbn[fst snd].
  assert(Hs:s<>r).
  { intro Heq;subst s;apply Hnew;apply Hseen;apply in_map_iff;exists(y,r);simpl;auto. }
  assert(Hvalid:Vertex right s).
  { apply seen_vertex with(seen:=seen);[unfold Vertex in Hr;lia|apply Hseen;apply in_map_iff;exists(y,s);simpl;auto]. }
  rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia).
  exact((proj1(Forall_forall _ _)Hpath)(y,s)Hin).
Qed.
Lemma parent_path_snoc right seen parents path r x:
  Zlength parents=right->Vertex right r->~In r(SeenRights right seen)->
  incl(map snd path)(SeenRights right seen)->ParentPath parents path->
  ParentPath(replace_Znth r x parents)(path++[(x,r)]).
Proof.
  intros Hlen Hr Hnew Hseen Hp;apply Forall_app;split.
  - eapply parent_path_preserve;eauto.
  - constructor;[cbn[fst snd];rewrite Znth_replace_Znth_Same by(unfold Vertex in Hr;lia);reflexivity|constructor].
Qed.
Lemma forest_discover edges root right old seen parents stack next finished x r:
  SearchState edges root right old seen parents stack next finished(-1)->
  Matching edges root right old->Vertex right r->~In r(SeenRights right seen)->
  Reached root old(SeenRights right seen)x->In(x,r)edges->
  Forest edges root right old(replace_Znth r 1 seen)(replace_Znth r x parents).
Proof.
  intros Hstate Hmatch Hr Hnew Hx He y Hy.
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hlen.
  pose proof(search_parent_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hplen.
  pose proof(search_forest _ _ _ _ _ _ _ _ _ _ Hstate)as Hforest.
  pose proof(seen_store_incl right seen r Hlen Hr)as Hincl.
  apply(reached_discover root right old seen r y Hlen Hr)in Hy.
  destruct Hy as[Hy|Hyr].
  - destruct(Hforest y Hy)as[path[Ha Hp]];exists path;split.
    + eapply active_seen_monotone;[exact Hincl|exact Ha].
    + eapply parent_path_preserve;[exact Hplen|exact Hr|exact Hnew|exact(active_path_seen _ _ _ _ _ _ _ Ha)|exact Hp].
  - destruct(Hforest x Hx)as[path[Ha Hp]];exists(path++[(x,r)]);split.
    + eapply active_seen_monotone with(seen:=r::SeenRights right seen).
      * intros s[Hs|Hs];[subst s;apply seen_store_members;[exact Hlen|exact Hr|left;reflexivity]|apply Hincl;exact Hs].
      * eapply active_matched_push;[exact Hmatch|exact Ha|exact He|exact Hyr|exact Hnew].
    + eapply parent_path_snoc;[exact Hplen|exact Hr|exact Hnew|exact(active_path_seen _ _ _ _ _ _ _ Ha)|exact Hp].
Qed.
Lemma row_closed_monotone edges right seen seen' x upto:
  incl(SeenRights right seen)(SeenRights right seen')->RowClosed edges seen right x upto->
  RowClosed edges seen' right x upto.
Proof. intros Hi Hclosed s Hs Hlt He;apply Hi;apply Hclosed;assumption. Qed.
Lemma frames_discover edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->Vertex right r->
  FramesClosed edges right(replace_Znth r 1 seen)stack next.
Proof.
  intros[[Hstate[Hpositive[Hx Hcursor]]]Hlast]Hr.
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hlength.
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hlen.
  pose proof(seen_store_incl right seen r Hlen Hr)as Hincl.
  unfold ScanNext in Hlength;rewrite replace_length in Hlength.
  intros i Hi;pose proof(search_frames_closed _ _ _ _ _ _ _ _ _ _ Hstate i Hi)as Hold.
  destruct(Z.eq_dec i(Zlength next-1))as[Heq|Hne].
  - subst i;unfold ScanNext in Hold;rewrite Znth_replace_Znth_Same in Hold by lia.
    intros s Hs Hlt He;destruct(Z_lt_ge_dec s r)as[Hbefore|Hnow].
    + apply Hincl;eapply Hold;[exact Hs|exact Hbefore|exact He].
    + assert(s=r)by lia;subst s;apply seen_store_members;[exact Hlen|exact Hr|left;reflexivity].
  - unfold ScanNext in Hold;rewrite Znth_replace_Znth_Diff in Hold by lia.
    eapply row_closed_monotone;[exact Hincl|exact Hold].
Qed.

Print Assumptions seen_zero_absent.
Print Assumptions seen_store_members.
Print Assumptions seen_store_incl.
Print Assumptions reached_discover.
Print Assumptions parent_path_preserve.
Print Assumptions parent_path_snoc.
Print Assumptions forest_discover.
Print Assumptions row_closed_monotone.
Print Assumptions frames_discover.

Lemma discovery_state edges root right old seen parents stack next finished x r stack' next' augment:
  RowOpen edges root right old seen parents stack next finished x r->
  Matching edges root right old->Vertex right r->Vertex(root+1)x->In(x,r)edges->
  ~In r(SeenRights right seen)->
  (0<=Mate old r\/r=augment)->(augment = -1\/augment=r)->
  (0<=augment->Vertex right augment /\Mate old augment = -1 /\
    exists path,SuccessPath edges root right old(replace_Znth r x parents)augment path)->
  Zlength stack'=Zlength next'->NoDup stack'->Forall(Vertex(root+1))stack'->
  Forall(Reached root old(SeenRights right(replace_Znth r 1 seen)))stack'->
  Forall(fun s=>0<=s<=right)next'->FramesClosed edges right(replace_Znth r 1 seen)stack' next'->
  (forall y,Reached root old(SeenRights right(replace_Znth r 1 seen))y->In y stack'\/In y finished)->
  SearchState edges root right old(replace_Znth r 1 seen)(replace_Znth r x parents)stack' next' finished augment.
Proof.
  intros Hopen Hmatch Hr Hx He Hnew Hmate Haugment Hsuccess Hlength' Hnd' Hvalid' Hreached' Hrange' Hframes' Hcover'.
  pose proof Hopen as[[Hstate[Hpositive[Hlast Hcursor]]]Hnext].
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hseenlen.
  pose proof(search_parent_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hparentlen.
  pose proof(seen_store_incl right seen r Hseenlen Hr)as Hincl.
  assert(Hreachedx:Reached root old(SeenRights right seen)x).
  { rewrite <-Hlast;apply(forall_nth _ _ (Zlength stack-1)0(search_stack_reached _ _ _ _ _ _ _ _ _ _ Hstate));lia. }
  constructor;try assumption.
  - rewrite replace_length;exact Hseenlen.
  - apply forall_replace;[exact(search_seen_values _ _ _ _ _ _ _ _ _ _ Hstate)|auto].
  - rewrite replace_length;exact Hparentlen.
  - apply forall_replace;[exact(search_parent_range _ _ _ _ _ _ _ _ _ _ Hstate)|unfold Vertex in Hx;lia].
  - intros s Hs Hseen;apply(seen_store_members right seen r s Hseenlen Hr)in Hseen.
    destruct Hseen as[->|Hseen].
    + rewrite Znth_replace_Znth_Same by(unfold Vertex in Hr;lia);exact He.
    + assert(Hne:s<>r)by(intro Heq;subst s;contradiction).
      rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia).
      exact(search_parent_edges _ _ _ _ _ _ _ _ _ _ Hstate s Hs Hseen).
  - intros s Hs Hnot.
    assert(Hne:s<>r).
    { intro Heq;subst s;apply Hnot;apply seen_store_members;[exact Hseenlen|exact Hr|left;reflexivity]. }
    rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia).
    apply(search_parent_unseen _ _ _ _ _ _ _ _ _ _ Hstate s Hs).
    intros Hsseen;apply Hnot;apply Hincl;exact Hsseen.
  - intros s Hseen;apply(seen_store_members right seen r s Hseenlen Hr)in Hseen.
    destruct Hseen as[->|Hseen];[exact Hmate|].
    destruct(search_seen_matched _ _ _ _ _ _ _ _ _ _ Hstate s Hseen)as[Hmatched|Hbad];[left;exact Hmatched|].
    pose proof(seen_vertex right seen s ltac:(unfold Vertex in Hr;lia)Hseen)as Hs;unfold Vertex in Hs;lia.
  - left;unfold Vertex in Hr;destruct Haugment;lia.
  - eapply forest_discover;[exact Hstate|exact Hmatch|exact Hr|exact Hnew|exact Hreachedx|exact He].
  - apply Forall_forall;intros y Hy.
    eapply reached_monotone;[exact Hincl|exact((proj1(Forall_forall _ _)(search_finished_reached _ _ _ _ _ _ _ _ _ _ Hstate))y Hy)].
  - intros y Hy;eapply row_closed_monotone;[exact Hincl|exact(search_finished_closed _ _ _ _ _ _ _ _ _ _ Hstate y Hy)].
Qed.
Print Assumptions discovery_state.

Lemma mate_absent pairs r:~In r(map snd pairs)->Mate pairs r = -1.
Proof.
  induction pairs as[|[x s]tail IH];cbn[map In Mate snd];intro Hnot;[reflexivity|].
  assert(Hsr:Z.eqb s r=false)by(apply Z.eqb_neq;tauto);rewrite Hsr;apply IH;tauto.
Qed.
Lemma matching_mate_free edges root right old r:
  Matching edges root right old->Mate old r<0->Mate old r = -1 /\~In r(map snd old).
Proof.
  intros Hmatch Hnegative.
  assert(Hfree:~In r(map snd old)).
  { intros Hin;apply in_map_iff in Hin;destruct Hin as[[y s][Heq Hin]];cbn[snd]in Heq;subst s.
    pose proof(matching_member _ _ _ _ _ _ Hmatch Hin)as[He[Hy Hr]].
    pose proof(mate_hit old y r(matching_right_unique _ _ _ _ Hmatch)Hin)as Hmate.
    unfold Vertex in Hy;lia. }
  split;[apply mate_absent;exact Hfree|exact Hfree].
Qed.
Lemma row_next_range edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->Vertex right r->
  Forall(fun s=>0<=s<=right)next.
Proof.
  intros[[Hstate[Hpositive[Hx Hcursor]]]Hlast]Hr.
  assert(Hnormalize:replace_Znth(Zlength(ScanNext next r)-1)(r+1)(ScanNext next r)=next).
  { unfold ScanNext;rewrite replace_length,replace_twice;rewrite <-Hlast;apply replace_Znth_Znth. }
  rewrite <-Hnormalize;apply forall_replace.
  - exact(search_next_range _ _ _ _ _ _ _ _ _ _ Hstate).
  - unfold Vertex in Hr;lia.
Qed.
Lemma row_current edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->
  Vertex(root+1)x /\Reached root old(SeenRights right seen)x.
Proof.
  intros[[Hstate[Hpositive[Hx Hcursor]]]Hlast];rewrite <-Hx;split.
  - apply(forall_nth _ _ (Zlength stack-1)0(search_stack_valid _ _ _ _ _ _ _ _ _ _ Hstate));lia.
  - apply(forall_nth _ _ (Zlength stack-1)0(search_stack_reached _ _ _ _ _ _ _ _ _ _ Hstate));lia.
Qed.
Lemma discover_free edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->
  Matching edges root right old->Vertex right r->In(x,r)edges->
  Znth r seen 0=0->Mate old r<0->
  RowResult edges root right old(replace_Znth r 1 seen)(replace_Znth r x parents)stack next finished x 0 r.
Proof.
  intros Hopen Hmatch Hr He Hzero Hnegative.
  pose proof Hopen as[[Hstate[Hpositive[Hlast Hcursor]]]Hlastnext].
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hlen.
  pose proof(search_parent_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hplen.
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hlength.
  unfold ScanNext in Hlength;rewrite replace_length in Hlength.
  pose proof(seen_zero_absent right seen r Hzero)as Hnew.
  destruct(row_current _ _ _ _ _ _ _ _ _ _ _ Hopen)as[Hx Hreachedx].
  destruct(matching_mate_free _ _ _ _ _ Hmatch Hnegative)as[Hmate Hfree].
  destruct(search_forest _ _ _ _ _ _ _ _ _ _ Hstate x Hreachedx)as[path[Hactive Hparent]].
  destruct(active_free_path _ _ _ _ _ _ _ _ Hactive He Hr Hnew Hfree)as[Hpath Hchain].
  assert(Hsuccess:SuccessPath edges root right old(replace_Znth r x parents)r(path++[(x,r)])).
  { unfold SuccessPath;split;[exact Hpath|split;[exact Hchain|split]].
    - eapply parent_path_snoc;[exact Hplen|exact Hr|exact Hnew|exact(active_path_seen _ _ _ _ _ _ _ Hactive)|exact Hparent].
    - exact(proj1(proj2(last_snoc_projections path x r))). }
  split;[|intros[Ha Hbad];unfold Vertex in Hr;lia].
  eapply discovery_state;[exact Hopen|exact Hmatch|exact Hr|exact Hx|exact He|exact Hnew|right;reflexivity|right;reflexivity| |exact Hlength| | | | | |].
  - intro Hnon;split;[exact Hr|split;[exact Hmate|exists(path++[(x,r)]);exact Hsuccess]].
  - exact(search_stack_nodup _ _ _ _ _ _ _ _ _ _ Hstate).
  - exact(search_stack_valid _ _ _ _ _ _ _ _ _ _ Hstate).
  - apply Forall_forall;intros y Hy;eapply reached_monotone.
    + apply seen_store_incl;[exact Hlen|exact Hr].
    + exact((proj1(Forall_forall _ _)(search_stack_reached _ _ _ _ _ _ _ _ _ _ Hstate))y Hy).
  - eapply row_next_range;[exact Hopen|exact Hr].
  - eapply frames_discover;[exact Hopen|exact Hr].
  - intros y Hy;apply(reached_discover root right old seen r y Hlen Hr)in Hy.
    destruct Hy as[Hy|Hyr].
    + exact(search_cover _ _ _ _ _ _ _ _ _ _ Hstate y Hy).
    + exfalso;apply Hfree;apply in_map_iff;exists(y,r);simpl;auto.
Qed.
Print Assumptions mate_absent.
Print Assumptions matching_mate_free.
Print Assumptions row_next_range.
Print Assumptions row_current.
Print Assumptions discover_free.

Lemma discover_matched edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->
  Matching edges root right old->0<=root->Vertex right r->In(x,r)edges->
  Znth r seen 0=0->0<=Mate old r->
  PushReady edges root right old(replace_Znth r 1 seen)(replace_Znth r x parents)stack next finished x r /\
  Zlength stack<root+1 /\Vertex root(Mate old r).
Proof.
  intros Hopen Hmatch Hroot Hr He Hzero Hnon.
  pose proof Hopen as[[Hstate[Hpositive[Hlast Hcursor]]]Hlastnext].
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hlen.
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hlength.
  unfold ScanNext in Hlength;rewrite replace_length in Hlength.
  pose proof(seen_zero_absent right seen r Hzero)as Hnew.
  destruct(row_current _ _ _ _ _ _ _ _ _ _ _ Hopen)as[Hx Hreachedx].
  pose proof(mate_member old r Hnon)as Hmatched.
  destruct(matching_member _ _ _ _ _ _ Hmatch Hmatched)as[Hedge[Hmatevalid Hright]].
  destruct(matched_push_has_room edges root right(root+1)old(SeenRights right seen)stack(Mate old r)r
    Hmatch ltac:(lia)ltac:(lia)(search_stack_nodup _ _ _ _ _ _ _ _ _ _ Hstate)
    (search_stack_valid _ _ _ _ _ _ _ _ _ _ Hstate)(search_stack_reached _ _ _ _ _ _ _ _ _ _ Hstate)
    Hmatched Hnew)as[Hnd[Hvalid Hroom]].
  split;[|split;[rewrite Zlength_correct;exact Hroom|exact Hmatevalid]].
  split;[|split;[exact Hpositive|split;[exact Hlast|exact Hlastnext]]].
  eapply discovery_state;[exact Hopen|exact Hmatch|exact Hr|exact Hx|exact He|exact Hnew|left;exact Hnon|left;reflexivity| | | | | | | |].
  - intro Hbad;lia.
  - rewrite !Zlength_app_cons;lia.
  - change(NoDup(stack++[Mate old r]));eapply Permutation_NoDup;[apply(Permutation_app_comm [Mate old r] stack)|exact Hnd].
  - apply Forall_app;split;[exact(search_stack_valid _ _ _ _ _ _ _ _ _ _ Hstate)|].
    constructor;[unfold Vertex in *;lia|constructor].
  - apply Forall_app;split.
    + apply Forall_forall;intros y Hy;eapply reached_monotone.
      * apply seen_store_incl;[exact Hlen|exact Hr].
      * exact((proj1(Forall_forall _ _)(search_stack_reached _ _ _ _ _ _ _ _ _ _ Hstate))y Hy).
    + constructor;[apply reached_discover;[exact Hlen|exact Hr|right;exact Hmatched]|constructor].
  - apply Forall_app;split;[eapply row_next_range;[exact Hopen|exact Hr]|].
    constructor;[unfold Vertex in Hr;lia|constructor].
  - intros i Hi;rewrite Zlength_app_cons in Hi.
    destruct(Z_lt_ge_dec i(Zlength stack))as[Hbefore|Hlastindex].
    + rewrite !app_Znth1 by lia;exact(frames_discover _ _ _ _ _ _ _ _ _ _ _ Hopen Hr i ltac:(lia)).
    + assert(i=Zlength stack)by lia;subst i;rewrite !app_Znth2 by lia.
      replace(Zlength stack-Zlength next)with 0 by lia.
      replace(Zlength stack-Zlength stack)with 0 by lia.
      change(RowClosed edges(replace_Znth r 1 seen)right(Mate old r)0).
      intros s Hs Hlt Hsedge;unfold Vertex in Hs;lia.
  - intros y Hy;apply(reached_discover root right old seen r y Hlen Hr)in Hy.
    destruct Hy as[Hy|Hyr].
    + destruct(search_cover _ _ _ _ _ _ _ _ _ _ Hstate y Hy)as[Hstack|Hdone];[left;apply in_or_app;left;exact Hstack|right;exact Hdone].
    + pose proof(mate_hit old y r(matching_right_unique _ _ _ _ Hmatch)Hyr)as Hmate.
      left;apply in_or_app;right;simpl;left;exact Hmate.
Qed.
Print Assumptions discover_matched.
