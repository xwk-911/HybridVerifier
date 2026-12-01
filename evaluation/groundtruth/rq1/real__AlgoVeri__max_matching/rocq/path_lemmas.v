Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib matching_lemmas augment_lemmas search_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma alternating_prepend old root next r tail :
  In (next,r) old -> Alternating old next tail ->
  Alternating old root ((root,r)::tail).
Proof.
  destruct tail as [|[x s] tail]; simpl; intros Hin H; [tauto|].
  destruct H as [Hx H]; subst x; auto.
Qed.

Lemma open_path_extend old root path current r next :
  OpenPath old root path current -> In (next,r) old ->
  OpenPath old root (path++[(current,r)]) next.
Proof.
  revert root. induction path as [|[x s] tail IH]; simpl; intros root H Hin.
  - subst root; split; [reflexivity|exists next;auto].
  - destruct H as [Hx [y [Hys Htail]]]. split; [exact Hx|].
    exists y; split; [exact Hys|apply IH;assumption].
Qed.

Lemma open_path_finish old root path current r :
  OpenPath old root path current -> ~ In r (map snd old) ->
  Alternating old root (path++[(current,r)]).
Proof.
  revert root. induction path as [|[x s] tail IH]; intros root H Hfree.
  - simpl in *; subst root; auto.
  - simpl in H. destruct H as [Hx [y [Hys Htail]]]; subst root.
    change (Alternating old x ((x,s)::(tail++[(current,r)]))).
    apply alternating_prepend with (next:=y); [exact Hys|apply IH;assumption].
Qed.

Lemma matching_snoc edges prefix right path x r :
  Matching edges prefix right path -> In (x,r) edges ->
  Vertex prefix x -> Vertex right r ->
  ~ In x (map fst path) -> ~ In r (map snd path) ->
  Matching edges prefix right (path++[(x,r)]).
Proof.
  intros H He Hx Hr Hleft Hright; constructor.
  - apply Forall_app; split; [exact(matching_edges _ _ _ _ H)|constructor;[simpl;auto|constructor]].
  - apply nodup_project_app; [exact(matching_left_unique _ _ _ _ H)|simpl;constructor;[tauto|constructor]|].
    intros e f Hin Hlast Heq. destruct Hlast as [Hlast|Hlast];[subst f|contradiction].
    simpl in Heq. apply Hleft. rewrite <- Heq. apply in_map;exact Hin.
  - apply nodup_project_app; [exact(matching_right_unique _ _ _ _ H)|simpl;constructor;[tauto|constructor]|].
    intros e f Hin Hlast Heq. destruct Hlast as [Hlast|Hlast];[subst f|contradiction].
    simpl in Heq. apply Hright. rewrite <- Heq. apply in_map;exact Hin.
Qed.

Lemma active_root edges root right old seen :
  0 <= root -> ActivePath edges root right old seen root [].
Proof.
  intro H; constructor.
  - constructor;constructor.
  - reflexivity.
  - unfold Vertex;lia.
  - simpl;tauto.
  - simpl;tauto.
  - apply reached_root.
  - intros x Hx;contradiction.
Qed.

Lemma active_seen_monotone edges root right old seen seen' current path :
  incl seen seen' -> ActivePath edges root right old seen current path ->
  ActivePath edges root right old seen' current path.
Proof.
  intros Hi [Hm Ho Hv Hf Hp Hc Hs]; constructor; auto.
  - intros x Hx. eapply reached_monotone;[exact Hi|apply Hp;exact Hx].
  - eapply reached_monotone;eauto.
  - intros r Hr;apply Hi;apply Hs;exact Hr.
Qed.

Lemma active_matched_push edges root right old seen current path r next :
  Matching edges root right old ->
  ActivePath edges root right old seen current path ->
  In (current,r) edges -> In (next,r) old -> ~ In r seen ->
  ActivePath edges root right old (r::seen) next (path++[(current,r)]).
Proof.
  intros Hold Hactive Hedge Hmate Hnew.
  destruct Hactive as [Hm Ho Hv Hf Hp Hc Hs].
  destruct (matching_member _ _ _ _ _ _ Hold Hmate) as [_ [Hnext Hr]].
  assert (Hrnew : ~ In r (map snd path)) by (intro Hin;apply Hnew;apply Hs;exact Hin).
  assert (Hfresh : ~ Reached root old seen next).
  { eapply new_right_new_left;eauto. }
  constructor.
  - apply matching_snoc;assumption.
  - apply open_path_extend;assumption.
  - unfold Vertex in *;lia.
  - rewrite map_app. intro Hin. apply in_app_iff in Hin.
    destruct Hin as [Hin|Hin].
    + apply Hfresh;apply Hp;exact Hin.
    + simpl in Hin. destruct Hin as [Heq|Hin];[subst next;contradiction|contradiction].
  - intros x Hin. rewrite map_app in Hin;apply in_app_iff in Hin.
    eapply reached_monotone with (seen:=seen);[intros a Ha;right;exact Ha|].
    destruct Hin as [Hin|Hin];[apply Hp;exact Hin|].
    simpl in Hin. destruct Hin as [Heq|Hin];[subst x;exact Hc|contradiction].
  - eapply reached_mate;[left;reflexivity|exact Hmate].
  - intros s Hin;rewrite map_app in Hin;apply in_app_iff in Hin.
    destruct Hin as [Hin|Hin];[right;apply Hs;exact Hin|].
    simpl in Hin;destruct Hin as [Heq|Hin];[subst s;left;reflexivity|contradiction].
Qed.

Lemma active_free_path edges root right old seen current path r :
  ActivePath edges root right old seen current path ->
  In (current,r) edges -> Vertex right r -> ~ In r seen ->
  ~ In r (map snd old) ->
  Matching edges (root+1) right (path++[(current,r)]) /\
  Alternating old root (path++[(current,r)]).
Proof.
  intros [Hm Ho Hv Hf Hp Hc Hs] He Hr Hnew Hfree;split.
  - apply matching_snoc;try assumption.
    intro Hin;apply Hnew;apply Hs;exact Hin.
  - apply open_path_finish;assumption.
Qed.

Lemma active_free_path_maximum edges root right old seen current path r :
  Maximum edges root right old ->
  ActivePath edges root right old seen current path ->
  In (current,r) edges -> Vertex right r -> ~ In r seen ->
  ~ In r (map snd old) ->
  Maximum edges (root+1) right (ReverseFlip old (path++[(current,r)])).
Proof.
  intros Hmax Hactive He Hr Hnew Hfree.
  destruct (active_free_path _ _ _ _ _ _ _ _ Hactive He Hr Hnew Hfree) as [Hm Ha].
  apply reverse_flip_maximum;assumption.
Qed.

Print Assumptions alternating_prepend.
Print Assumptions open_path_extend.
Print Assumptions open_path_finish.
Print Assumptions matching_snoc.
Print Assumptions active_root.
Print Assumptions active_seen_monotone.
Print Assumptions active_matched_push.
Print Assumptions active_free_path.
Print Assumptions active_free_path_maximum.
