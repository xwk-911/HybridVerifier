Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import spec_lib matching_lemmas augment_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma remove_right_commute old r s :
  RemoveRight r (RemoveRight s old) = RemoveRight s (RemoveRight r old).
Proof.
  unfold RemoveRight. induction old as [|e old IH]; simpl; auto.
  destruct (Z.eqb (snd e) r) eqn:Hr;
  destruct (Z.eqb (snd e) s) eqn:Hs; simpl; rewrite ?Hr,?Hs; simpl; congruence.
Qed.

Lemma remove_right_cons e old r :
  snd e <> r -> RemoveRight r (e::old) = e::RemoveRight r old.
Proof.
  intro H. unfold RemoveRight; simpl. apply Z.eqb_neq in H; rewrite H; reflexivity.
Qed.

Lemma remove_right_flip old path r :
  ~ In r (map snd path) ->
  RemoveRight r (FlipChain old path) = FlipChain (RemoveRight r old) path.
Proof.
  revert old. induction path as [|e tail IH]; intros old Hnot; [reflexivity|].
  change (RemoveRight r (e::FlipChain (RemoveRight (snd e) old) tail) =
    e::FlipChain (RemoveRight (snd e) (RemoveRight r old)) tail).
  simpl in Hnot.
  rewrite remove_right_cons by tauto.
  rewrite IH by tauto. rewrite remove_right_commute; reflexivity.
Qed.

Lemma reverse_flip_equals_forward old path :
  NoDup (map snd path) -> ReverseFlip old path = FlipChain old path.
Proof.
  induction path as [|e tail IH]; simpl; intro H; auto.
  inversion H as [|? ? Hnot Htail]; subst.
  rewrite IH by exact Htail. rewrite remove_right_flip by exact Hnot; reflexivity.
Qed.

Lemma reverse_flip_maximum edges root right old path :
  Maximum edges root right old -> Matching edges (root+1) right path ->
  Alternating old root path ->
  Maximum edges (root+1) right (ReverseFlip old path).
Proof.
  intros Hmax Hpath Hchain. rewrite reverse_flip_equals_forward.
  - apply augmenting_path_preserves_maximum; assumption.
  - exact (matching_right_unique _ _ _ _ Hpath).
Qed.

Lemma root_unmatched edges root right old :
  Matching edges root right old -> ~ In root (map fst old).
Proof.
  intros H Hin. apply in_map_iff in Hin.
  destruct Hin as [[x r] [Heq Hin]]; simpl in Heq; subst x.
  pose proof (matching_member _ _ _ _ _ _ H Hin) as [_ [Hx _]].
  unfold Vertex in Hx; lia.
Qed.

Lemma reached_root root old seen : Reached root old seen root.
Proof. unfold Reached; auto. Qed.

Lemma reached_mate root old seen x r :
  In r seen -> In (x,r) old -> Reached root old seen x.
Proof. intros Hr Hxr; right; exists r; auto. Qed.

Lemma reached_monotone root old seen seen' x :
  incl seen seen' -> Reached root old seen x -> Reached root old seen' x.
Proof.
  intros Hi [Hx|[r [Hr Hxr]]]; [left;exact Hx|right;exists r;auto].
Qed.

Lemma new_right_new_left edges root right old seen x r :
  Matching edges root right old -> In (x,r) old -> ~ In r seen ->
  ~ Reached root old seen x.
Proof.
  intros H Hxr Hnew [Hx|[s [Hs Hxs]]].
  - subst x. apply (root_unmatched _ _ _ _ H).
    apply in_map_iff; exists(root,r);simpl;auto.
  - pose proof (projection_injective fst old (x,r) (x,s)
      (matching_left_unique _ _ _ _ H) Hxr Hxs eq_refl) as Heq.
    injection Heq as Hrs; subst s; contradiction.
Qed.

Lemma reached_closure_certificate edges root right old seen :
  Matching edges root right old ->
  (forall r, In r seen -> exists x, In (x,r) old) ->
  (forall x r, Reached root old seen x -> In (x,r) edges -> In r seen) ->
  FailedSearch edges root old seen (Reached root old seen).
Proof.
  intros H Hmatched Hclosed; constructor.
  - apply reached_root.
  - exact Hclosed.
  - intros x r Hxr Hr; eapply reached_mate; eauto.
  - exact Hmatched.
Qed.

Lemma empty_stack_failure edges root right old seen finished stack :
  Maximum edges root right old -> stack = [] ->
  (forall x, Reached root old seen x -> In x finished \/ In x stack) ->
  (forall x r, In x finished -> In (x,r) edges -> In r seen) ->
  (forall r, In r seen -> exists x, In (x,r) old) ->
  Maximum edges (root+1) right old.
Proof.
  intros Hmax Hstack Hcover Hdone Hmatched.
  apply (failed_search_preserves_maximum _ _ _ _ seen (Reached root old seen)); [exact Hmax|].
  eapply reached_closure_certificate; [exact (proj1 Hmax)|exact Hmatched|].
  intros x r Hx He. apply Hdone with (x:=x); [|exact He].
  destruct (Hcover x Hx) as [Hin|Hin]; [exact Hin|subst stack;contradiction].
Qed.

Lemma vertex_in_vertices count x : Vertex count x -> In x (Vertices count).
Proof.
  unfold Vertex,Vertices. intros [Hx Hbound]. apply in_map_iff.
  exists (Z.to_nat x); split; [rewrite Z2Nat.id by lia;reflexivity|].
  apply in_seq. split; [lia|]. apply Z2Nat.inj_lt; lia.
Qed.

Lemma distinct_vertices_bound count stack :
  0 <= count -> NoDup stack -> Forall (Vertex count) stack ->
  Z.of_nat (length stack) <= count.
Proof.
  intros Hcount Hnd Hvalid.
  assert (Hi : incl stack (Vertices count)).
  { intros x Hin. apply vertex_in_vertices.
    apply (proj1 (Forall_forall _ _) Hvalid); exact Hin. }
  pose proof (NoDup_incl_length Hnd Hi) as Hlength.
  unfold Vertices in Hlength. rewrite length_map,length_seq in Hlength.
  apply Nat2Z.inj_le in Hlength. rewrite Z2Nat.id in Hlength by lia; exact Hlength.
Qed.

(* In a matched-right push, a newly seen right discovers a new left.  The
   resulting distinct vertex stack has room before the C writes stack[top]. *)
Lemma matched_push_has_room edges prefix right total old seen stack x r :
  Matching edges prefix right old -> 0 <= total -> prefix <= total ->
  NoDup stack -> Forall (Vertex total) stack ->
  Forall (Reached prefix old seen) stack ->
  In (x,r) old -> ~ In r seen ->
  NoDup (x::stack) /\ Forall (Vertex total) (x::stack) /\
  Z.of_nat (length stack) < total.
Proof.
  intros Hmatch Htotal Hprefix Hnd Hvertices Hreached Hxr Hnew.
  assert (Hfresh : ~ In x stack).
  { intro Hin. apply (new_right_new_left _ _ _ _ _ _ _ Hmatch Hxr Hnew).
    apply (proj1 (Forall_forall _ _) Hreached); exact Hin. }
  assert (Hx : Vertex total x).
  { pose proof (matching_member _ _ _ _ _ _ Hmatch Hxr) as [_ [Hx _]].
    unfold Vertex in *; lia. }
  assert (Hnd' : NoDup (x::stack)) by (constructor;assumption).
  assert (Hvalid : Forall (Vertex total) (x::stack)) by (constructor;assumption).
  split; [exact Hnd'|split;[exact Hvalid|]].
  pose proof (distinct_vertices_bound _ _ Htotal Hnd' Hvalid) as Hbound.
  change (Z.of_nat (S (length stack)) <= total) in Hbound.
  rewrite Nat2Z.inj_succ in Hbound; lia.
Qed.

Print Assumptions remove_right_commute.
Print Assumptions remove_right_cons.
Print Assumptions remove_right_flip.
Print Assumptions reverse_flip_equals_forward.
Print Assumptions reverse_flip_maximum.
Print Assumptions root_unmatched.
Print Assumptions reached_root.
Print Assumptions reached_mate.
Print Assumptions reached_monotone.
Print Assumptions new_right_new_left.
Print Assumptions reached_closure_certificate.
Print Assumptions empty_stack_failure.
Print Assumptions vertex_in_vertices.
Print Assumptions distinct_vertices_bound.
Print Assumptions matched_push_has_room.
