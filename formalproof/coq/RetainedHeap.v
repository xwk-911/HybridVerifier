From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState PredicateConsume.
Import ListNotations.
Set Implicit Arguments.

(* Ordered deletion, with multiplicity. Mere membership is insufficient to
   transport a separating witness in the presence of repeated resources. *)
Inductive retained_resources : list resource ->list resource ->Prop :=
  | RR_empty : forall hs,retained_resources [] hs
  | RR_keep : forall r xs ys,retained_resources xs ys ->retained_resources(r::xs)(r::ys)
  | RR_drop : forall r xs ys,retained_resources xs ys ->retained_resources xs(r::ys).
Lemma retained_refl hs : retained_resources hs hs.
Proof. induction hs; constructor; assumption. Qed.
Lemma retained_trans xs ys zs : retained_resources xs ys ->retained_resources ys zs ->retained_resources xs zs.
Proof.
  intros A B; revert xs A; induction B; intros xs0 A.
  - inversion A; constructor.
  - inversion A; subst; [constructor|constructor; apply IHB; assumption|apply RR_drop,IHB; assumption].
  - apply RR_drop,IHB,A.
Qed.
Lemma retained_filter keep hs : retained_resources(filter keep hs)hs.
Proof. induction hs; cbn; [constructor|destruct(keep a); constructor; assumption]. Qed.
Lemma retained_filter_mono keep xs ys : retained_resources xs ys ->retained_resources(filter keep xs)(filter keep ys).
Proof.
  intro H; induction H; cbn; [constructor|destruct(keep r); [constructor|]; assumption|destruct(keep r); [constructor|]; assumption].
Qed.
Lemma retained_forall P xs ys : retained_resources xs ys ->Forall P ys ->Forall P xs.
Proof. intro R; induction R; intro H; [constructor|inversion H; constructor; auto|inversion H; auto]. Qed.
Lemma retained_filter_cover keep xs ys : retained_resources xs ys ->Forall(fun r=>keep r=true)xs ->retained_resources xs(filter keep ys).
Proof.
  intro R; induction R; intro H; cbn; [constructor| |].
  - inversion H; subst; rewrite H2; constructor; apply IHR,H3.
  - destruct(keep r); [constructor|]; apply IHR,H.
Qed.

Fixpoint annotated_heap (meaning:resource->SL) hs : SL := match hs with
  | []=>emp | r::rest=>sep(meaning r)(annotated_heap meaning rest)end.
Lemma retained_annotated_heap xs ys : retained_resources xs ys ->forall meaning m p,
  annotated_heap meaning ys m p ->exists q,subperm q p /\annotated_heap meaning xs m q.
Proof.
  intro R; induction R; intros meaning m p Heap.
  - exists(fun _=>False); split; intros a H; contradiction.
  - destruct Heap as[pr[pt[D[J[Head Tail]]]]].
    destruct(IHR meaning m pt Tail)as[q[Sub Rest]].
    exists(union_perm pr q); split.
    + intros a[Own|Own]; apply J; [left; exact Own|right; apply Sub,Own].
    + exists pr,q; split; [intros a A B; apply(D a A),Sub,B|]. split; [intro a; reflexivity|auto].
  - destruct Heap as[pr[pt[D[J[Head Tail]]]]].
    destruct(IHR meaning m pt Tail)as[q[Sub Rest]]. exists q; split; [intros a H; apply J; right; apply Sub,H|exact Rest].
Qed.
Lemma retained_heap_witness pred rho xs ys m p : retained_resources xs ys ->heap_meaning pred rho ys m p ->
  exists q,subperm q p /\heap_meaning pred rho xs m q.
Proof.
  assert(forall hs,heap_meaning pred rho hs=annotated_heap(resource_meaning pred rho)hs)as Same.
  { intro hs; induction hs; cbn; congruence. }
  rewrite !Same; intros R Heap; exact(@retained_annotated_heap xs ys R(resource_meaning pred rho)m p Heap).
Qed.

Lemma retained_member xs ys : retained_resources xs ys ->forall r,In r xs ->In r ys.
Proof.
  intro Ret; induction Ret; intros q Member; [contradiction|destruct Member as[<-|Member]; [left; reflexivity|right; apply IHRet,Member]|right; apply IHRet,Member].
Qed.
Lemma retained_variables xs ys : retained_resources xs ys ->forall z,
  In z(flat_map resource_vars xs) ->In z(flat_map resource_vars ys).
Proof.
  intros Ret z Member; apply in_flat_map in Member as[r[Inr Vars]].
  apply in_flat_map; exists r; split; [eapply retained_member; eassumption|exact Vars].
Qed.
