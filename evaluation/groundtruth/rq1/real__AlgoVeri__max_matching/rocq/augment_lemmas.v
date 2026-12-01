Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib matching_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma projection_injective {A B} (project : A -> B) xs a b :
  NoDup (map project xs) -> In a xs -> In b xs -> project a = project b -> a = b.
Proof.
  induction xs as [|x xs IH]; simpl; intros Hnd Ha Hb Heq; [tauto|].
  inversion Hnd as [|? ? Hnot Htail]; subst.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb]; subst; auto.
  - exfalso; apply Hnot. rewrite Heq. apply in_map; exact Hb.
  - exfalso; apply Hnot. rewrite <- Heq. apply in_map; exact Ha.
Qed.

Lemma remove_right_member old removed x r :
  In (x,r) (RemoveRight removed old) <-> In (x,r) old /\ r <> removed.
Proof.
  unfold RemoveRight. rewrite filter_In. simpl.
  rewrite negb_true_iff, Z.eqb_neq; tauto.
Qed.

Lemma remove_right_fresh old r : ~ In r (map snd (RemoveRight r old)).
Proof.
  intro Hin. apply in_map_iff in Hin.
  destruct Hin as [[x s] [Heq Hin]]; simpl in Heq; subst s.
  apply remove_right_member in Hin; tauto.
Qed.

Lemma filter_project_absent {A} (project : A -> Z) xs value :
  ~ In value (map project xs) ->
  filter (fun e => negb (Z.eqb (project e) value)) xs = xs.
Proof.
  induction xs as [|x xs IH]; simpl; intro H; auto.
  assert (Hne : project x <> value) by tauto.
  apply Z.eqb_neq in Hne. rewrite Hne; simpl. f_equal. apply IH; tauto.
Qed.

Lemma filter_project_present_length {A} (project : A -> Z) xs value :
  NoDup (map project xs) -> In value (map project xs) ->
  length xs = S (length (filter (fun e => negb (Z.eqb (project e) value)) xs)).
Proof.
  induction xs as [|x xs IH]; simpl; intros Hnd Hin; [tauto|].
  inversion Hnd as [|? ? Hnot Htail]; subst.
  destruct (Z.eqb (project x) value) eqn:Heq; simpl.
  - apply Z.eqb_eq in Heq. subst value.
    rewrite filter_project_absent by exact Hnot; reflexivity.
  - apply Z.eqb_neq in Heq. assert (Ht : In value (map project xs)) by tauto.
    specialize (IH Htail Ht). simpl; lia.
Qed.

Lemma remove_matched_left_fresh edges prefix right old x r :
  Matching edges prefix right old -> In (x,r) old ->
  ~ In x (map fst (RemoveRight r old)).
Proof.
  intros H Hxr Hin. apply in_map_iff in Hin.
  destruct Hin as [[y s] [Heq Hin]]; simpl in Heq; subst y.
  apply remove_right_member in Hin. destruct Hin as [Hxs Hne].
  pose proof (projection_injective fst old (x,r) (x,s)
    (matching_left_unique _ _ _ _ H) Hxr Hxs eq_refl) as Heq.
  injection Heq as Hrs. apply Hne. symmetry; exact Hrs.
Qed.

Lemma matching_cons edges prefix right old x r :
  Matching edges prefix right old -> In (x,r) edges ->
  Vertex prefix x -> Vertex right r ->
  ~ In x (map fst old) -> ~ In r (map snd old) ->
  Matching edges prefix right ((x,r)::old).
Proof.
  intros [He Hl Hr] Hedge Hx Hy Hnotx Hnotr.
  constructor; simpl; constructor; auto.
Qed.

Lemma matching_tail edges prefix right e tail :
  Matching edges prefix right (e::tail) -> Matching edges prefix right tail.
Proof.
  intros [He Hl Hr]; constructor; inversion He; inversion Hl; inversion Hr; auto.
Qed.

Lemma flip_chain_member old path e :
  In e (FlipChain old path) -> In e old \/ In e path.
Proof.
  revert old. induction path as [|[x r] tail IH]; simpl; intros old Hin; auto.
  destruct Hin as [Heq|Hin]; [right;left;exact Heq|].
  apply IH in Hin. destruct Hin as [Hin|Hin]; [left|right;right;exact Hin].
  unfold RemoveRight in Hin. apply filter_In in Hin; tauto.
Qed.

Lemma flip_chain_project_fresh (project : Edge -> Z) old path x :
  ~ In x (map project old) -> ~ In x (map project path) ->
  ~ In x (map project (FlipChain old path)).
Proof.
  intros Ho Hp Hin. apply in_map_iff in Hin. destruct Hin as [e [Heq Hin]].
  apply flip_chain_member in Hin. destruct Hin as [Hin|Hin].
  - apply Ho. rewrite <- Heq. apply in_map; exact Hin.
  - apply Hp. rewrite <- Heq. apply in_map; exact Hin.
Qed.

Lemma alternating_remove_irrelevant old root path removed :
  ~ In removed (map snd path) -> Alternating old root path ->
  Alternating (RemoveRight removed old) root path.
Proof.
  revert old root. induction path as [|[x r] tail IH]; simpl; intros old root Hnot H; [tauto|].
  destruct H as [Hx Hrest]; split; [exact Hx|].
  destruct tail as [|[y s] rest].
  - simpl in *. intro Hin. apply Hrest. apply in_map_iff in Hin.
    destruct Hin as [[a b] [Heq Hin]]; simpl in Heq; subst b.
    apply remove_right_member in Hin. apply in_map_iff. exists (a,r); simpl; tauto.
  - destruct Hrest as [Hyr Htail]. split.
    + apply remove_right_member. split; [exact Hyr|]. intro Heq; subst removed; apply Hnot; auto.
    + apply IH; [simpl in *; tauto|exact Htail].
Qed.

Lemma flip_chain_correct edges prefix right old path root :
  Matching edges prefix right old -> Matching edges prefix right path ->
  ~ In root (map fst old) -> Alternating old root path ->
  Matching edges prefix right (FlipChain old path) /\
  length (FlipChain old path) = S (length old).
Proof.
  revert old root. induction path as [|[x r] tail IH]; intros old root Hold Hpath Hroot Hchain.
  { simpl in Hchain; contradiction. }
  assert (Hedge : In (x,r) edges /\ Vertex prefix x /\ Vertex right r).
  { eapply matching_member; [exact Hpath|left;reflexivity]. }
  assert (Hleft : ~ In x (map fst tail)).
  { pose proof (matching_left_unique _ _ _ _ Hpath) as Hnd; inversion Hnd; assumption. }
  assert (Hright : ~ In r (map snd tail)).
  { pose proof (matching_right_unique _ _ _ _ Hpath) as Hnd; inversion Hnd; assumption. }
  simpl in Hchain. destruct Hchain as [Hx Hrest]; subst root.
  destruct tail as [|[y s] rest].
  - simpl in *. unfold RemoveRight.
    rewrite filter_project_absent by exact Hrest. split; [|reflexivity].
    apply matching_cons; tauto.
  - destruct Hrest as [Hyr Hchain].
    assert (Hremoved : Matching edges prefix right (RemoveRight r old)).
    { apply matching_filter; exact Hold. }
    assert (Hfree : ~ In y (map fst (RemoveRight r old))).
    { eapply remove_matched_left_fresh; eauto. }
    assert (Hchain' : Alternating (RemoveRight r old) y ((y,s)::rest)).
    { apply alternating_remove_irrelevant; assumption. }
    destruct (IH (RemoveRight r old) y Hremoved (matching_tail _ _ _ _ _ Hpath) Hfree Hchain')
      as [Hfinal Hlength].
    split.
    + change (Matching edges prefix right ((x,r)::FlipChain (RemoveRight r old) ((y,s)::rest))).
      apply matching_cons; try tauto.
      * apply flip_chain_project_fresh; [|exact Hleft].
        intro Hin. apply Hroot. apply in_map_iff in Hin.
        destruct Hin as [e [Heq Hin]]. unfold RemoveRight in Hin.
        apply filter_In in Hin. apply in_map_iff. exists e; tauto.
      * apply flip_chain_project_fresh; [apply remove_right_fresh|exact Hright].
    + change (S (length (FlipChain (RemoveRight r old) ((y,s)::rest))) = S (length old)).
      f_equal. etransitivity; [exact Hlength|].
      assert (Hin : In r (map snd old)) by (apply in_map_iff;exists(y,r);simpl;auto).
      pose proof (filter_project_present_length snd old r
        (matching_right_unique _ _ _ _ Hold) Hin) as Hlen.
      symmetry. exact Hlen.
Qed.

Lemma augmenting_path_preserves_maximum edges root right old path :
  Maximum edges root right old -> Matching edges (root+1) right path ->
  Alternating old root path ->
  Maximum edges (root+1) right (FlipChain old path).
Proof.
  intros Hmax Hpath Hchain.
  assert (Hfresh : ~ In root (map fst old)).
  { intro Hin. apply in_map_iff in Hin.
    destruct Hin as [[x r] [Heq Hin]]; simpl in Heq; subst x.
    destruct (matching_member _ _ _ _ _ _ (proj1 Hmax) Hin) as [_ [Hx _]].
    unfold Vertex in Hx; lia. }
  assert (Hold : Matching edges (root+1) right old).
  { eapply matching_prefix_mono with (p:=root); [lia|exact(proj1 Hmax)]. }
  destruct (flip_chain_correct _ _ _ _ _ _ Hold Hpath Hfresh Hchain) as [Hflip Hlength].
  eapply augmentation_preserves_maximum; eauto.
Qed.

Print Assumptions projection_injective.
Print Assumptions remove_right_member.
Print Assumptions remove_right_fresh.
Print Assumptions filter_project_absent.
Print Assumptions filter_project_present_length.
Print Assumptions remove_matched_left_fresh.
Print Assumptions matching_cons.
Print Assumptions matching_tail.
Print Assumptions flip_chain_member.
Print Assumptions flip_chain_project_fresh.
Print Assumptions alternating_remove_irrelevant.
Print Assumptions flip_chain_correct.
Print Assumptions augmenting_path_preserves_maximum.
