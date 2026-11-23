From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes PredicateConsume
  ProductionBinders WriteBounds QuantifiedSupport ReadCPS ResourceFilter.
Import ListNotations.
Set Implicit Arguments.

(* Havoc operates on existing resources selected by the caller's modification
   analysis. Only the CONTENTS of an initialized selected cell become fresh;
   its address and type, and every unselected resource, remain unchanged. *)
Definition havoc_resource (selected : resource -> bool) r n : resource * nat := match r with
  | Storage (Cell a T (Some _)) => if selected r then (Storage (Cell a T (Some (Sym n))),S n) else (r,n)
  | _ => (r,n) end.
Fixpoint havoc_heap selected hs n : list resource * nat := match hs with
  | [] => ([],n)
  | r::hs => let '(r',n1) := havoc_resource selected r n in
      let '(hs',next) := havoc_heap selected hs n1 in (r'::hs',next) end.

(* The concrete shape required at a loop cutpoint. A selected initialized cell
   may contain any value; it is still allocated, typed and owned. Unselected
   resources must retain their meaning. This condition is later discharged by
   the loop's write-set/frame argument, not by assuming havoc soundness. *)
Definition havoc_resource_meaning (selected : resource -> bool) pred rho r : SL := match r with
  | Storage (Cell a T (Some _)) => if selected r
      then sl_exists (fun v : nat => data_at (denote rho a) T v)
      else resource_meaning pred rho r
  | _ => resource_meaning pred rho r end.
Fixpoint havoc_heap_meaning selected pred rho hs : SL := match hs with
  | [] => emp | r::hs => sep (havoc_resource_meaning selected pred rho r) (havoc_heap_meaning selected pred rho hs) end.
Lemma havoc_resource_meaning_agree selected pred rho rho' r : agree_on (resource_vars r) rho rho' ->
  forall m p, havoc_resource_meaning selected pred rho r m p <-> havoc_resource_meaning selected pred rho' r m p.
Proof.
  intros A m p; destruct r as [[a T [v|]]|id args]; cbn.
  - destruct (selected (Storage (Cell a T (Some v)))); [|exact (@resource_agree pred rho rho' (Storage (Cell a T (Some v))) A m p)].
    assert (denote rho a=denote rho' a) as Eq.
    { apply term_agree; intros x H; apply A; cbn; apply in_or_app; auto. }
    rewrite Eq; reflexivity.
  - exact (@resource_agree pred rho rho' (Storage (Cell a T None)) A m p).
  - exact (@resource_agree pred rho rho' (Predicate id args) A m p).
Qed.
Lemma havoc_heap_meaning_agree hs : forall selected pred rho rho',
  agree_on (flat_map resource_vars hs) rho rho' -> forall m p,
  havoc_heap_meaning selected pred rho hs m p <-> havoc_heap_meaning selected pred rho' hs m p.
Proof.
  induction hs as [|r hs IH]; intros selected pred rho rho' A m p; cbn; [reflexivity|].
  apply agree_app in A as [Ar Ah]; unfold sep.
  setoid_rewrite (@havoc_resource_meaning_agree selected pred rho rho' r Ar m).
  setoid_rewrite (IH selected pred rho rho' Ah m); reflexivity.
Qed.
Lemma havoc_resource_monotone selected r n : n<=snd (havoc_resource selected r n).
Proof. destruct r as [[a T [v|]]|id args]; cbn; try lia; destruct (selected (Storage (Cell a T (Some v)))); cbn; lia. Qed.
Lemma havoc_resource_bounded selected r n : below n (resource_vars r) ->
  below (snd (havoc_resource selected r n)) (resource_vars (fst (havoc_resource selected r n))).
Proof.
  intro B; destruct r as [[a T [v|]]|id args]; cbn in *; try exact B.
  destruct (selected (Storage (Cell a T (Some v)))); cbn; [|exact B].
  apply below_app in B as [Ba Bv]; apply below_app; split.
  - exact (@below_mono n (S n) _ (Nat.le_succ_diag_r n) Ba).
  - intros x [<-|[]]; lia.
Qed.
Lemma havoc_heap_monotone hs : forall selected n, n<=snd (havoc_heap selected hs n).
Proof.
  induction hs as [|r hs IH]; intros selected n; cbn; [lia|].
  pose proof (@havoc_resource_monotone selected r n) as R.
  destruct (havoc_resource selected r n) as [r' n1]; cbn in R.
  pose proof (IH selected n1) as H; destruct (havoc_heap selected hs n1) as [hs' next]; cbn in *; lia.
Qed.
Lemma havoc_heap_bounded hs : forall selected n,
  below n (flat_map resource_vars hs) ->
  below (snd (havoc_heap selected hs n)) (flat_map resource_vars (fst (havoc_heap selected hs n))).
Proof.
  induction hs as [|r hs IH]; intros selected n B; cbn in *; [exact B|].
  apply below_app in B as [Br Bh].
  pose proof (@havoc_resource_monotone selected r n) as Le.
  pose proof (@havoc_resource_bounded selected r n Br) as Bound.
  destruct (havoc_resource selected r n) as [r' n1]; cbn in Le,Bound.
  pose proof (IH selected n1 (@below_mono n n1 _ Le Bh)) as Bounds.
  pose proof (@havoc_heap_monotone hs selected n1) as Next.
  destruct (havoc_heap selected hs n1) as [hs' next]; cbn in *.
  apply below_app; split; [exact (@below_mono n1 next _ Next Bound)|exact Bounds].
Qed.
Lemma havoc_resource_realizes selected pred rho r n m p : below n (resource_vars r) ->
  havoc_resource_meaning selected pred rho r m p ->
  exists rho', agrees_below n rho rho' /\ resource_meaning pred rho' (fst (havoc_resource selected r n)) m p.
Proof.
  intros B Target; destruct r as [[a T [v|]]|id args]; cbn in Target |- *.
  - destruct (selected (Storage (Cell a T (Some v)))) eqn:Sel.
    + destruct Target as [value Cell]. exists (assign_symbol rho n value); split.
      * intros x H; unfold assign_symbol; destruct (Nat.eq_dec x n); congruence || lia.
      * cbn; unfold assign_symbol at 2; destruct (Nat.eq_dec n n); [|contradiction].
        assert (denote (assign_symbol rho n value) a=denote rho a) as Addr.
        { apply term_agree; intros x H; unfold assign_symbol; destruct (Nat.eq_dec x n); [subst x|reflexivity].
          specialize (B n ltac:(cbn; apply in_or_app; auto)); lia. }
        rewrite Addr; exact Cell.
    + exists rho; split; [intros x H; reflexivity|exact Target].
  - exists rho; split; [intros x H; reflexivity|exact Target].
  - exists rho; split; [intros x H; reflexivity|exact Target].
Qed.
Theorem havoc_heap_realizes hs : forall selected pred rho n m p,
  below n (flat_map resource_vars hs) -> havoc_heap_meaning selected pred rho hs m p ->
  exists rho', agrees_below n rho rho' /\ heap_meaning pred rho' (fst (havoc_heap selected hs n)) m p.
Proof.
  induction hs as [|r hs IH]; intros selected pred rho n m p B Target; cbn in B,Target |- *.
  - exists rho; split; [intros x H; reflexivity|exact Target].
  - apply below_app in B as [Br Bh]; destruct Target as [pr [ph [D [Join [R H]]]]].
    pose proof (@havoc_resource_monotone selected r n) as Le.
    pose proof (@havoc_resource_bounded selected r n Br) as Bound.
    destruct (@havoc_resource_realizes selected pred rho r n m pr Br R) as [rho1 [A1 R1]].
    destruct (havoc_resource selected r n) as [r' n1]; cbn in Le,Bound,R1.
    assert (havoc_heap_meaning selected pred rho1 hs m ph) as H1.
    { apply (@havoc_heap_meaning_agree hs selected pred rho rho1 (bounded_agreement Bh A1) m ph); exact H. }
    destruct (IH selected pred rho1 n1 m ph (@below_mono n n1 _ Le Bh) H1) as [rho2 [A2 H2]].
    destruct (havoc_heap selected hs n1) as [hs' next]; cbn in H2 |- *.
    exists rho2; split.
    + intros x Hx; rewrite A2; [apply A1; exact Hx|lia].
    + exists pr,ph; split; [exact D|]. split; [exact Join|]. split; [|exact H2].
      apply (@resource_agree pred rho1 rho2 r' (bounded_agreement Bound A2) m pr); exact R1.
Qed.
Lemma heap_implies_havoc_shape hs : forall selected pred rho m p,
  heap_meaning pred rho hs m p -> havoc_heap_meaning selected pred rho hs m p.
Proof.
  induction hs as [|r hs IH]; intros selected pred rho m p H; cbn in *; [exact H|].
  destruct H as [pr [ph [D [Join [R H]]]]]; exists pr,ph; split; [exact D|]. split; [exact Join|]. split; [|apply IH,H].
  destruct r as [[a T [v|]]|id args]; cbn in *; try exact R.
  destruct (selected (Storage (Cell a T (Some v)))) ; [exists (denote rho v); exact R|exact R].
Qed.

(* Implements the body-entry projection in the Typst loop rule. 'keep' selects
   retained private locals; 'selected' selects possibly modified cells. Neither
   old NL nor optimistic caches are carried into a complete invariant proof. *)
Definition loop_seed keep selected s n :=
  let '(hs,next) := havoc_heap selected (filter keep (h (freeze s))) n in
  (State (Snapshot false [] hs [] (gamma (freeze s)) (pi (freeze s))) (vcs s),next).
Theorem loop_seed_sound keep selected pred nl rho s n w p :
  bounded_state n s -> subperm p (wperm w) ->
  havoc_heap_meaning selected pred rho (filter keep (h (freeze s))) (wmem w) p ->
  env_matches rho (gamma (freeze s)) (wenv w) -> Forall (fun P => prop_meaning P rho) (pi (freeze s)) ->
  exists rho', agrees_below n rho rho' /\ n<=snd (loop_seed keep selected s n) /\
    models pred nl rho' (fst (loop_seed keep selected s n)) w /\
    heap_wf (freeze (fst (loop_seed keep selected s n))) /\
    bounded_state (snd (loop_seed keep selected s n)) (fst (loop_seed keep selected s n)).
Proof.
  intros Bs Sub Shape Env Path.
  assert (below n (flat_map resource_vars (filter keep (h (freeze s))))) as Bh.
  { apply filtered_resources_bounded,bound_h,Bs. }
  destruct (@havoc_heap_realizes (filter keep (h (freeze s))) selected pred rho n (wmem w) p Bh Shape) as [rho' [Agree Heap]].
  pose proof (@havoc_heap_monotone (filter keep (h (freeze s))) selected n) as Le.
  pose proof (@havoc_heap_bounded (filter keep (h (freeze s))) selected n Bh) as Bound.
  unfold loop_seed; destruct (havoc_heap selected (filter keep (h (freeze s))) n) as [hs next] eqn:E; cbn in Heap,Le,Bound |- *.
  assert (env_matches rho' (gamma (freeze s)) (wenv w)) as Env'.
  { apply Forall_forall; intros xt Member; apply Forall_forall with (x:=xt) in Env; [|exact Member].
    unfold env_matches in *; rewrite <- (@term_agree rho rho' (snd xt)); [exact Env|].
    apply bounded_agreement with (n:=n); [exact (@below_flat_member (nat * term) (fun xt => term_vars (snd xt)) n (gamma (freeze s)) xt (bound_gamma Bs) Member)|exact Agree]. }
  assert (Forall (fun P => prop_meaning P rho') (pi (freeze s))) as Path'.
  { apply Forall_forall; intros P Member; apply Forall_forall with (x:=P) in Path; [|exact Member].
    assert (agree_on (prop_vars P) rho rho') as Ap.
    { intros x Hx; symmetry; apply Agree,Bs; unfold snapshot_vars; repeat rewrite in_app_iff; right; right; right; left.
      apply in_flat_map; exists P; auto. }
    exact (proj1 (prop_stable P Ap) Path). }
  exists rho'; split; [exact Agree|]. split; [exact Le|]. split.
  - split; [exists p; auto|]. split; [constructor|]. split; [exact Env'|]. split; [exact Path'|constructor].
  - split; [split; [constructor|reflexivity]|].
    unfold bounded_state,snapshot_vars; cbn. intros x Hx; repeat rewrite in_app_iff in Hx; cbn in Hx.
    destruct Hx as [Hh|[Hg|[Hp|[]]]]; [apply Bound,Hh| |].
    + assert (x<n) by (apply (bound_gamma Bs); exact Hg); lia.
    + assert (x<n) by (apply Bs; unfold snapshot_vars; repeat rewrite in_app_iff; tauto); lia.
Qed.

(* At the initial loop entry no frame assumption is needed: projecting an
   actually modeled heap and weakening selected values supplies the shape. *)
Corollary loop_seed_entry keep selected pred nl rho s n w :
  bounded_state n s -> models pred nl rho s w ->
  exists rho', agrees_below n rho rho' /\ n<=snd (loop_seed keep selected s n) /\
    models pred nl rho' (fst (loop_seed keep selected s n)) w /\
    heap_wf (freeze (fst (loop_seed keep selected s n))) /\
    bounded_state (snd (loop_seed keep selected s n)) (fst (loop_seed keep selected s n)).
Proof.
  intros B [[p [Sub Heap]] [_ [Env [Path _]]]].
  destruct (@filter_heap_subperm pred rho keep (h (freeze s)) (wmem w) p Heap) as [q [Subq Heapq]].
  eapply loop_seed_sound with (p:=q); eauto using heap_implies_havoc_shape.
  intros a H; apply Sub,Subq,H.
Qed.
