Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma nodup_project_filter {A B} (project : A -> B) (keep : A -> bool) xs :
  NoDup (map project xs) -> NoDup (map project (filter keep xs)).
Proof.
  induction xs as [|x xs IH]; simpl; intro H; [constructor|].
  inversion H as [|? ? Hnot Htail]; subst.
  destruct (keep x); simpl; [constructor|]; auto.
  intro Hin; apply Hnot. apply in_map_iff in Hin.
  destruct Hin as [y [Heq Hy]]. apply filter_In in Hy.
  apply in_map_iff. exists y; tauto.
Qed.

Lemma nodup_project_app {A B} (project : A -> B) xs ys :
  NoDup (map project xs) -> NoDup (map project ys) ->
  (forall x y, In x xs -> In y ys -> project x <> project y) ->
  NoDup (map project (xs ++ ys)).
Proof.
  intros Hx Hy Hcross. rewrite map_app.
  induction xs as [|x xs IH]; simpl in *; auto.
  inversion Hx as [|? ? Hnot Htail]; subst. constructor.
  - intro Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin]; auto.
    apply in_map_iff in Hin. destruct Hin as [y [Heq Hin]].
    apply (Hcross x y); auto.
  - apply IH; auto.
Qed.

Lemma matching_filter edges prefix right pairs keep :
  Matching edges prefix right pairs ->
  Matching edges prefix right (filter keep pairs).
Proof.
  intro H; destruct H as [He Hl Hr]. constructor.
  - apply Forall_forall. intros e Hin. apply filter_In in Hin.
    apply (proj1 (Forall_forall _ _) He); tauto.
  - apply nodup_project_filter; exact Hl.
  - apply nodup_project_filter; exact Hr.
Qed.

Lemma matching_member edges prefix right pairs x r :
  Matching edges prefix right pairs -> In (x,r) pairs ->
  In (x,r) edges /\ Vertex prefix x /\ Vertex right r.
Proof.
  intros H Hin. exact ((proj1 (Forall_forall _ _) (matching_edges _ _ _ _ H)) (x,r) Hin).
Qed.

Lemma matching_prefix_mono edges p q right pairs :
  p <= q -> Matching edges p right pairs -> Matching edges q right pairs.
Proof.
  intros Hpq [He Hl Hr]. constructor; auto.
  apply Forall_forall. intros [x r] Hin.
  apply (proj1 (Forall_forall _ _) He) in Hin.
  unfold Vertex in *; simpl in *; intuition lia.
Qed.

Lemma inside_member rights pairs x r :
  In (x,r) (Inside rights pairs) <-> In (x,r) pairs /\ In r rights.
Proof.
  unfold Inside. rewrite filter_In. unfold RightSeen; simpl.
  destruct (in_dec Z.eq_dec r rights); intuition discriminate.
Qed.

Lemma outside_member rights pairs x r :
  In (x,r) (Outside rights pairs) <-> In (x,r) pairs /\ ~ In r rights.
Proof.
  unfold Outside. rewrite filter_In. unfold RightSeen; simpl.
  destruct (in_dec Z.eq_dec r rights); simpl; intuition discriminate.
Qed.

Lemma partition_length rights pairs :
  (length pairs = length (Inside rights pairs) + length (Outside rights pairs))%nat.
Proof.
  unfold Inside, Outside. induction pairs as [|e pairs IH]; simpl; auto.
  destruct (RightSeen rights e); simpl; lia.
Qed.

Lemma matching_inside_bound edges p q right old other rights :
  Matching edges p right old -> Matching edges q right other ->
  (forall r, In r rights -> exists x, In (x,r) old) ->
  (length (Inside rights other) <= length (Inside rights old))%nat.
Proof.
  intros Hold Hother Hcovered.
  assert (Hnd : NoDup (map snd (Inside rights other))).
  { apply nodup_project_filter. exact (matching_right_unique _ _ _ _ Hother). }
  assert (Hi : incl (map snd (Inside rights other)) (map snd (Inside rights old))).
  { intros r Hin. apply in_map_iff in Hin.
    destruct Hin as [[x r'] [Heq Hin]]; simpl in Heq; subst r'.
    apply inside_member in Hin. destruct Hin as [Hin Hr].
    destruct (Hcovered r Hr) as [y Hy].
    apply in_map_iff. exists (y,r); split; [reflexivity|].
    apply inside_member; auto. }
  pose proof (NoDup_incl_length Hnd Hi) as Hlen.
  rewrite !length_map in Hlen; exact Hlen.
Qed.

Lemma failed_replacement_matching edges root right old other rights reached :
  Matching edges root right old -> Matching edges (root+1) right other ->
  FailedSearch edges root old rights reached ->
  Matching edges root right (Inside rights old ++ Outside rights other).
Proof.
  intros Hold Hother Hfailed.
  assert (Hout : Matching edges root right (Outside rights other)).
  { constructor.
    - apply Forall_forall. intros [x r] Hin.
      apply outside_member in Hin. destruct Hin as [Hin Hnot].
      destruct (matching_member _ _ _ _ _ _ Hother Hin) as [He [Hx Hr]].
      split; [exact He|split; [|exact Hr]]. unfold Vertex in *; simpl in *.
      assert (x <> root).
      { intro Hxroot; subst x. apply Hnot.
        eapply (failed_closed _ _ _ _ _ Hfailed); [apply (failed_root _ _ _ _ _ Hfailed)|exact He]. }
      lia.
    - apply nodup_project_filter; exact (matching_left_unique _ _ _ _ Hother).
    - apply nodup_project_filter; exact (matching_right_unique _ _ _ _ Hother). }
  assert (Hin : Matching edges root right (Inside rights old)).
  { apply matching_filter; exact Hold. }
  constructor.
  - apply Forall_app; split; [exact (matching_edges _ _ _ _ Hin)|exact (matching_edges _ _ _ _ Hout)].
  - apply nodup_project_app; [exact (matching_left_unique _ _ _ _ Hin)|exact (matching_left_unique _ _ _ _ Hout)|].
    intros [x r] [y s] Hxr Hys Heq; simpl in Heq; subst y.
    apply inside_member in Hxr. apply outside_member in Hys.
    destruct Hxr as [Hxr Hr]; destruct Hys as [Hys Hs].
    apply Hs. eapply (failed_closed _ _ _ _ _ Hfailed).
    + eapply (failed_mates_reached _ _ _ _ _ Hfailed); eauto.
    + exact (proj1 (matching_member _ _ _ _ _ _ Hother Hys)).
  - apply nodup_project_app; [exact (matching_right_unique _ _ _ _ Hin)|exact (matching_right_unique _ _ _ _ Hout)|].
    intros [x r] [y s] Hxr Hys Heq; simpl in Heq; subst s.
    apply inside_member in Hxr. apply outside_member in Hys. tauto.
Qed.

(* The failed DFS preserves optimality on the enlarged prefix.  Its proof
   compares against every matching, not just a particular greedy matching. *)
Lemma failed_search_preserves_maximum edges root right old rights reached :
  Maximum edges root right old ->
  FailedSearch edges root old rights reached ->
  Maximum edges (root+1) right old.
Proof.
  intros [Hold Hmax] Hfailed; split.
  - eapply matching_prefix_mono with (p := root); [lia|exact Hold].
  - intros other Hother.
    pose proof (failed_replacement_matching _ _ _ _ _ _ _ Hold Hother Hfailed) as Hreplacement.
    specialize (Hmax _ Hreplacement). rewrite length_app in Hmax.
    pose proof (matching_inside_bound _ _ _ _ _ _ _ Hold Hother
      (failed_rights_matched _ _ _ _ _ Hfailed)) as Hbound.
    pose proof (partition_length rights other). lia.
Qed.

Lemma matching_left_projection_bound edges prefix right pairs lefts :
  Matching edges prefix right pairs ->
  (forall x r, In (x,r) pairs -> In x lefts) ->
  (length pairs <= length lefts)%nat.
Proof.
  intros H Hcover.
  assert (Hi : incl (map fst pairs) lefts).
  { intros x Hin. apply in_map_iff in Hin.
    destruct Hin as [[a b] [Heq Hin]]; simpl in Heq; subst a. eauto. }
  pose proof (NoDup_incl_length (matching_left_unique _ _ _ _ H) Hi) as Hlen.
  rewrite length_map in Hlen; exact Hlen.
Qed.

Lemma prefix_drop_root edges root right other :
  Matching edges (root+1) right other ->
  Matching edges root right (filter (fun e => negb (Z.eqb (fst e) root)) other).
Proof.
  intro H. constructor.
  - apply Forall_forall. intros [x r] Hin.
    apply filter_In in Hin. destruct Hin as [Hin Hne]; simpl in Hne.
    apply negb_true_iff in Hne. apply Z.eqb_neq in Hne.
    destruct (matching_member _ _ _ _ _ _ H Hin) as [He [Hx Hr]].
    unfold Vertex in *; simpl in *; intuition lia.
  - apply nodup_project_filter; exact (matching_left_unique _ _ _ _ H).
  - apply nodup_project_filter; exact (matching_right_unique _ _ _ _ H).
Qed.

Lemma unique_left_root_bound (pairs : list Edge) (root : Z) :
  NoDup (map fst pairs) ->
  (length (filter (fun e => Z.eqb (fst e) root) pairs) <= 1)%nat.
Proof.
  intro Hnd.
  assert (Hnd' : NoDup (map fst (filter (fun e => Z.eqb (fst e) root) pairs))).
  { apply nodup_project_filter; exact Hnd. }
  assert (Hi : incl (map fst (filter (fun e => Z.eqb (fst e) root) pairs)) [root]).
  { intros x Hin. apply in_map_iff in Hin.
    destruct Hin as [[a b] [Heq Hin]]; simpl in Heq; subst a.
    apply filter_In in Hin. destruct Hin as [_ Heq].
    simpl in Heq. apply Z.eqb_eq in Heq; subst x; simpl; auto. }
  pose proof (NoDup_incl_length Hnd' Hi) as Hlen.
  rewrite length_map in Hlen; exact Hlen.
Qed.

Lemma filter_complement_length {A} (keep : A -> bool) xs :
  (length xs = length (filter keep xs) + length (filter (fun x => negb (keep x)) xs))%nat.
Proof. induction xs as [|x xs IH]; simpl; auto; destruct (keep x); simpl; lia. Qed.

Lemma prefix_growth_bound edges root right old other :
  Maximum edges root right old -> Matching edges (root+1) right other ->
  (length other <= S (length old))%nat.
Proof.
  intros [Hold Hmax] Hother.
  pose proof (prefix_drop_root _ _ _ _ Hother) as Hdrop.
  specialize (Hmax _ Hdrop).
  pose proof (unique_left_root_bound other root (matching_left_unique _ _ _ _ Hother)) as Hone.
  pose proof (filter_complement_length (fun e : Edge => Z.eqb (fst e) root) other) as Hsplit.
  rewrite Hsplit. replace (S (length old)) with (1 + length old)%nat by lia.
  apply Nat.add_le_mono; assumption.
Qed.

Lemma augmentation_preserves_maximum edges root right old augmented :
  Maximum edges root right old ->
  Matching edges (root+1) right augmented ->
  length augmented = S (length old) ->
  Maximum edges (root+1) right augmented.
Proof.
  intros Hmax Haug Hlength; split; [exact Haug|].
  intros other Hother. rewrite Hlength.
  eapply prefix_growth_bound; eauto.
Qed.

Lemma empty_prefix_maximum edges right : Maximum edges 0 right [].
Proof.
  split; [constructor; constructor|]. intros other Hother.
  destruct other as [|[x r] tail]; simpl; [lia|].
  pose proof (matching_member _ _ _ _ _ _ Hother (or_introl eq_refl)) as [_ [Hx _]].
  unfold Vertex in Hx; lia.
Qed.

Lemma maximum_answer edges left right pairs :
  Maximum edges left right pairs ->
  MaximumAnswer left right edges (Z.of_nat (length pairs)).
Proof. intro H; split; [lia|exists pairs; auto]. Qed.

Print Assumptions nodup_project_filter.
Print Assumptions nodup_project_app.
Print Assumptions matching_filter.
Print Assumptions matching_member.
Print Assumptions matching_prefix_mono.
Print Assumptions inside_member.
Print Assumptions outside_member.
Print Assumptions partition_length.
Print Assumptions matching_inside_bound.
Print Assumptions failed_replacement_matching.
Print Assumptions failed_search_preserves_maximum.
Print Assumptions matching_left_projection_bound.
Print Assumptions prefix_drop_root.
Print Assumptions unique_left_root_bound.
Print Assumptions filter_complement_length.
Print Assumptions prefix_growth_bound.
Print Assumptions augmentation_preserves_maximum.
Print Assumptions empty_prefix_maximum.
Print Assumptions maximum_answer.
