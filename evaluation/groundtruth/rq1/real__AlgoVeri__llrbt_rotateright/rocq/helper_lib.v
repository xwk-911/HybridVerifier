Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Sorted.
Require Import Coq.micromega.Lia.
Require Import PVbenchAlgoVeri.AlgoVeri.llrbt_rotateright.rocq.spec_lib.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma join_rotation col ha hb hc :
 JoinHeight col (JoinHeight 1 ha hb) hc = JoinHeight col ha (JoinHeight 1 hb hc).
Proof.
 destruct ha as [ha|], hb as [hb|], hc as [hc|]; cbn [JoinHeight];
 repeat match goal with
 | |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); cbn [JoinHeight]
 end; cbn in *; try reflexivity; try congruence; try lia; f_equal; lia.
Qed.

Lemma join_flip col ha hb hc hd : 0 <= col <= 1 ->
 JoinHeight (1-col) (JoinHeight col ha hb) (JoinHeight col hc hd) =
 JoinHeight col (JoinHeight (1-col) ha hb) (JoinHeight (1-col) hc hd).
Proof.
 intros Hcol. assert (col=0 \/ col=1) as [Hzero|Hone] by lia; subst col;
 destruct ha as [ha|], hb as [hb|], hc as [hc|], hd as [hd|]; cbn [JoinHeight];
 repeat match goal with
 | |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); cbn [JoinHeight]
 end; cbn in *; try reflexivity; try congruence; try lia; f_equal; lia.
Qed.

Lemma height_positive tree : match Height tree with None => True | Some h => 1 <= h end.
Proof.
 induction tree as [|node_id key col ltree IHl rtree IHr]; [cbn; lia|].
 cbn [Height]. unfold JoinHeight.
 destruct (Height ltree) as [lh|], (Height rtree) as [rh|]; try exact I.
 destruct (Z.eqb lh rh); [|exact I]. destruct (Z.eqb col 0); lia.
Qed.

Lemma right_elements root child rv cv col a b c :
 Elements (Node child cv col a (Node root rv 1 b c)) =
 Elements (Node root rv col (Node child cv 1 a b) c).
Proof. cbn [Elements]. rewrite <- app_assoc. reflexivity. Qed.

Lemma left_elements root child rv cv col a b c :
 Elements (Node child cv col (Node root rv 1 a b) c) =
 Elements (Node root rv col a (Node child cv 1 b c)).
Proof. cbn [Elements]. rewrite <- app_assoc. reflexivity. Qed.

Lemma rotation_right_result root child rv cv col a b c :
 BST (Node root rv col (Node child cv 1 a b) c) ->
 RotationResult (Node root rv col (Node child cv 1 a b) c)
                (Node child cv col a (Node root rv 1 b c)).
Proof.
 intros Hbst. unfold RotationResult.
 pose proof (right_elements root child rv cv col a b c) as Helements.
 split; [unfold BST in *; rewrite Helements; assumption|]. split; [exact Helements|].
 split; [|reflexivity]. unfold BlackHeight. cbn [Height]. rewrite join_rotation. reflexivity.
Qed.

Lemma rotation_left_result root child rv cv col a b c :
 BST (Node root rv col a (Node child cv 1 b c)) ->
 RotationResult (Node root rv col a (Node child cv 1 b c))
                (Node child cv col (Node root rv 1 a b) c).
Proof.
 intros Hbst. unfold RotationResult.
 pose proof (left_elements root child rv cv col a b c) as Helements.
 split; [unfold BST in *; rewrite Helements; assumption|]. split; [exact Helements|].
 split; [|reflexivity]. unfold BlackHeight. cbn [Height]. rewrite join_rotation. reflexivity.
Qed.

Lemma flip_result root li ri rv lv uv col a b c d : 0 <= col <= 1 ->
 FlipResult
   (Node root rv col (Node li lv (1-col) a b) (Node ri uv (1-col) c d))
   (Node root rv (1-col) (Node li lv col a b) (Node ri uv col c d)).
Proof.
 intros Hcol. unfold FlipResult. split; [reflexivity|]. split; [reflexivity|].
 split; [unfold BST; cbn [Elements]; tauto|]. split; [|reflexivity].
 unfold BlackHeight. cbn [Height]. rewrite join_flip by assumption. reflexivity.
Qed.

Fixpoint UpstreamBlackHeight (tree : Tree) : Z :=
 match tree with
 | Empty => 1
 | Node _ _ col ltree rtree =>
   let lh := UpstreamBlackHeight ltree in
   let rh := UpstreamBlackHeight rtree in
   if (Z.eqb lh (-1) || Z.eqb rh (-1))%bool then -1
   else if Z.eqb lh rh then lh + (if Z.eqb col 0 then 1 else 0) else -1
 end.

Lemma black_height_upstream tree : BlackHeight tree = UpstreamBlackHeight tree.
Proof.
 induction tree as [|node_id key col ltree IHl rtree IHr]; [reflexivity|].
 cbn [UpstreamBlackHeight]. rewrite <- IHl, <- IHr.
 unfold BlackHeight. cbn [Height].
 pose proof (height_positive ltree) as Hlpos.
 pose proof (height_positive rtree) as Hrpos.
 destruct (Height ltree) as [lh|], (Height rtree) as [rh|]; cbn [JoinHeight];
 repeat match goal with
 | |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); cbn [JoinHeight]
 end; cbn in *; try reflexivity; try congruence; try lia; f_equal; lia.
Qed.


Lemma strongly_sorted_append (xs ys : list Z) :
  StronglySorted Z.lt (xs++ys) <->
  StronglySorted Z.lt xs /\ StronglySorted Z.lt ys /\
  (forall x y, In x xs -> In y ys -> x<y).
Proof.
  induction xs as [|x xs IH].
  - cbn. split.
    + intros H. split; [constructor|]. split; [assumption|]. intros a b Ha. contradiction.
    + intros [_ [H _]]. assumption.
  - split.
    + intros H. apply StronglySorted_inv in H. destruct H as [Htail Hfirst].
      apply IH in Htail. destruct Htail as [Hxs [Hys Hcross]].
      apply Forall_app in Hfirst. destruct Hfirst as [Hfirstxs Hfirstys].
      split; [constructor; assumption|]. split; [assumption|].
      intros a b Ha Hb. destruct Ha as [Heq|Ha].
      * subst a. rewrite Forall_forall in Hfirstys. apply Hfirstys. assumption.
      * apply Hcross; assumption.
    + intros [Hxs [Hys Hcross]]. apply StronglySorted_inv in Hxs.
      destruct Hxs as [Htail Hfirst]. constructor.
      * apply IH. split; [assumption|]. split; [assumption|].
        intros a b Ha Hb. apply Hcross; [right|]; assumption.
      * apply Forall_app. split; [assumption|].
        apply Forall_forall. intros y Hy. apply Hcross; [left; reflexivity|assumption].
Qed.

Fixpoint RecursiveBST (tree : Tree) : Prop :=
  match tree with
  | Empty => True
  | Node _ key _ ltree rtree =>
      RecursiveBST ltree /\ RecursiveBST rtree /\
      Forall (fun x => x<key) (Elements ltree) /\
      Forall (fun x => key<x) (Elements rtree)
  end.

Lemma bst_recursive tree : BST tree <-> RecursiveBST tree.
Proof.
  unfold BST. induction tree as [|node_id key col ltree IHl rtree IHr].
  - cbn [Elements RecursiveBST]. split; intros; [exact I|constructor].
  - cbn [Elements RecursiveBST]. rewrite strongly_sorted_append. split.
    + intros [Hleft [Hright Hcross]]. apply StronglySorted_inv in Hright.
      destruct Hright as [Hright Hgreater].
      split; [apply IHl; assumption|]. split; [apply IHr; assumption|].
      split; [|assumption]. apply Forall_forall. intros x Hx.
      apply (Hcross x key Hx). left. reflexivity.
    + intros [Hleft [Hright [Hless Hgreater]]].
      split; [apply IHl; assumption|]. split; [constructor; [apply IHr|]; assumption|].
      intros x y Hx Hy. destruct Hy as [Heq|Hy].
      * subst y. rewrite Forall_forall in Hless. apply Hless. assumption.
      * rewrite Forall_forall in Hless, Hgreater.
        specialize (Hless x Hx). specialize (Hgreater y Hy). lia.
Qed.
