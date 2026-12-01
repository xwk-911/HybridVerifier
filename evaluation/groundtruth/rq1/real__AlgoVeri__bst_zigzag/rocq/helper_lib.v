Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Sorted.
Require Import Coq.micromega.Lia.
Require Import PVbenchAlgoVeri.AlgoVeri.bst_zigzag.rocq.spec_lib.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma zig_elements root child root_value child_value a b c :
  Elements (Node child child_value a (Node root root_value b c)) =
  Elements (Node root root_value (Node child child_value a b) c).
Proof. cbn [Elements]. rewrite <- app_assoc. reflexivity. Qed.

Lemma zag_elements root child root_value child_value a b c :
  Elements (Node child child_value (Node root root_value a b) c) =
  Elements (Node root root_value a (Node child child_value b c)).
Proof. symmetry. apply zig_elements. Qed.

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
  | Node _ key ltree rtree =>
      RecursiveBST ltree /\ RecursiveBST rtree /\
      Forall (fun x => x<key) (Elements ltree) /\
      Forall (fun x => key<x) (Elements rtree)
  end.

Lemma bst_recursive tree : BST tree <-> RecursiveBST tree.
Proof.
  unfold BST. induction tree as [|node_id key ltree IHl rtree IHr].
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
