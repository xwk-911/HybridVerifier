(* Supporting lemmas for the manual proof. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.QCP_demos_LLM Require Import sll_lib.
From FP Require Import SetsFixedpoints.
Require Import MonadLib.StateRelMonad.StateRelMonad.
Export MonadNotation.
Require Import PVbench.Algorithms.sll_merge_sort.rocq.helper_lib.
Local Open Scope monad.
Local Open Scope sac.
Import ListNotations.
Local Open Scope list.

(* From QCP's MonadLib/Examples/mergesort.v: the monadic merge sort is a sorted permutation. *)

Lemma split_rec_rel_unfold: split_rec_rel' == split_rec_rel_f split_rec_rel'.
Proof.
  intros.
  unfold split_rec_rel'.
  apply Lfix_fixpoint'.
  unfold split_rec_rel_f.
  mono_cont_auto.
Qed. 


Lemma split_rec_rel_eval_xnil: forall p q P, 
  P -@ (split_rec_rel' (nil, p, q)) -⥅ 
  P ♯ (p, q).
Proof.
  intros.
  erewrite (program_para_equiv (split_rec_rel_unfold)).
  unfold split_rec_rel_f.
  apply  highret_eval2.
Qed.


Lemma split_rel_eval_xnotnil: forall z x p q,
  forall P X, safeExec P (split_rec_rel' (z::x, p, q)) X ->
              safeExec P (x <- split_rec_rel' (x, q, z::p) ;; reversepair x ) X.
Proof. 
  unfold split_rel, reversepair. intros.
  erewrite (program_para_equiv (split_rec_rel_unfold)) in H.
  unfold split_rec_rel_f in H.
  apply H.
Qed.

Lemma bind_2_reversepair_equiv_Id: 
  (fun p => z <- reversepair p ;; reversepair z) == ret.
Proof.
  intros [x y].
  unfold reversepair;sets_unfold.
  intros s [u v] s'.
  split;intros.
  - destruct H as ([x' y'] & s'' & ? & ? ).
    unfold_monad in H. destruct H.
    unfold_monad in H0. destruct H0.
    inversion H; inversion H0. subst.
    unfold_monad. auto.
  - unfold_monad in H. destruct H.
    inversion H;subst.
    do 3 eexists.
    split;eauto.
    cbn. sets_unfold. unfold_monad. auto.
Qed.

Lemma mergesortrec_unfold: mergesortrec == mergesortrec_f mergesortrec.
Proof.
  intros.
  unfold mergesortrec.
  apply Lfix_fixpoint'.
  unfold mergesortrec_f.
  mono_cont_auto.
Qed.



Theorem merge_perm:
  forall l1 l2,
    Hoare (fun _ => True) 
          (merge_rel l1 l2) 
          (fun r _  => Permutation (l1 ++ l2) r).
Proof.
  intros.
  unfold merge_rel.
  eapply Hoare_conseq_pre.
  2: 
  apply (Hoare_repeat_break _
           (fun '(l1', l2', l3') _ =>
              Permutation (l1 ++ l2) (l1' ++ l2' ++ l3'))).
  { intros. simpl. rewrite app_nil_r. reflexivity. } 

  intros [[l1' l2'] l3'].
  unfold merge_body.
  destruct l1' as [ | x l1']; [| destruct l2' as [| y l2']].
  + hoare_auto.
    rewrite H; simpl.
    apply Permutation_app_comm.
  + hoare_auto.
    rewrite H.
    rewrite Permutation_app_comm.
    reflexivity.
  + hoare_auto. 
    - rewrite H0.
      rewrite ! app_assoc.
      rewrite (Permutation_app_comm _ [x]).
      reflexivity.
    - rewrite H0.
      apply Permutation_app; [reflexivity |].
      rewrite ! app_assoc.
      rewrite (Permutation_app_comm _ [y]).
      reflexivity.
Qed.

Lemma incr_app_cons: forall l1 x l2,
  incr (l1 ++ [x]) ->
  incr (x :: l2) ->
  incr (l1 ++ x :: l2).
Proof.
  intros.
  simpl in H0.
  destruct l1 as [| a l1]; simpl in *.
  { tauto. }
  revert a H; induction l1; simpl; intros.
  + tauto.
  + split; [tauto |].
    apply IHl1.
    tauto.
Qed.

Lemma incr_app_cons_inv1: forall l1 x l2,
  incr (l1 ++ x :: l2) ->
  incr (l1 ++ [x]).
Proof.
  intros.
  destruct l1 as [| a l1]; simpl in *.
  { tauto. }
  revert a H; induction l1; simpl; intros.
  + tauto.
  + split; [tauto |].
    apply IHl1.
    tauto.
Qed.

Lemma incr_app_cons_inv2: forall l1 x l2,
  incr (l1 ++ x :: l2) ->
  incr (x :: l2).
Proof.
  intros.
  simpl.
  induction l1; simpl in *.
  + tauto.
  + apply IHl1.
    destruct l1; simpl in *; tauto.
Qed.

Theorem merge_incr:
  forall l1 l2,
    incr l1 ->
    incr l2 ->
    Hoare (fun _ => True) (merge_rel l1 l2) (fun r _ => incr r).
Proof.
  intros.
  unfold merge_rel.
  eapply Hoare_conseq_pre.
  2:
  apply (Hoare_repeat_break _
           (fun '(l1', l2', l3') _ => 
              incr (l3' ++ l1') /\
              incr (l3' ++ l2'))).
  1: {
    tauto.
  }
  clear l1 l2 H H0.
  intros [[l1 l2] l3].
  unfold merge_body.
  destruct l1 as [ | x l1]; [| destruct l2 as [| y l2]].
  + hoare_auto. tauto.
  + hoare_auto. tauto.
  + hoare_auto.
    - split.
      * rewrite <- app_assoc.
        tauto.
      * rewrite <- app_assoc.
        simpl.
        destruct H0.
        apply incr_app_cons_inv1 in H0.
        apply incr_app_cons_inv2 in H1.
        apply incr_app_cons; simpl in *; tauto.
    - split.
      * rewrite <- app_assoc.
        simpl.
        destruct H0.
        apply incr_app_cons_inv1 in H1.
        apply incr_app_cons_inv2 in H0.
        apply incr_app_cons; simpl in *; tauto.
      * rewrite <- app_assoc.
        tauto.
Qed.

Theorem functional_correctness_merge:
  forall l1 l2,
    incr l1 ->
    incr l2 ->
    Hoare (fun _ => True)
          (merge_rel l1 l2)
          (fun l3 _ => Permutation (l1 ++ l2) l3 /\ incr l3).
Proof.
  intros.
  apply Hoare_conj.
  + apply merge_perm.
  + apply merge_incr; tauto.
Qed.


Theorem functional_correctness_split:
  forall l,
    Hoare (fun _ => True)
          (split_rel l)
          (fun '(l1, l2) _ => Permutation l (l1 ++ l2) /\ (0 <= length l1 - length l2 <= 1)%nat).
Proof.
  intros.
  unfold split_rel, split_rec_rel'.
  apply Hoare_conseq_post with (Q2 := fun '(l1, l2) _ => 
  Permutation ((fst (fst (l, @nil Z, @nil Z))) ++ (snd (fst (l, [], @nil Z))) ++ (snd (l, @nil Z, []))) (l1 ++ l2) /\ 
  (@length Z (snd (fst (l, [], @nil Z))) <= length l1 /\
   @length Z (snd (l, @nil Z, [])) <= length l2 /\
   length l2 - @length Z (snd (l, @nil Z, [])) <= length l1 - @length Z (snd (fst (l, [], @nil Z))) <= S (length l2 - @length Z (snd (l, @nil Z, []))))%nat).
  { simpl. rewrite app_nil_r. 
    intros [l1  l2];intros.
    split; try tauto.
    lia. }
  hoare_fix_nolv_auto ((list Z * list Z)%type * list Z)%type.
  simpl;intros * H [[l0 l1] l2]. simpl.
  destruct l0.
  - hoare_auto. split;auto. lia.
  - eapply Hoare_bind;[apply H |].
    simpl.
    intros [? ?].
    unfold reversepair.
    hoare_auto.
    split.
    + rewrite (Permutation_app_comm l1 l2).
      rewrite !Permutation_middle.
      destruct H0 as [H0 _].
      rewrite H0.
      apply Permutation_app_comm.
    + lia. 
Qed.


Theorem functional_correctness_mergesort:
  forall l,
    Hoare ATrue (mergesortrec l) (fun l0 _ => Permutation l l0 /\ incr l0).
Proof.
  intros.
  unfold mergesortrec, ATrue.
  hoare_fix_nolv_auto (list Z).
  simpl.
  intros.
  unfold mergesortrec_f.
  eapply Hoare_bind;[apply functional_correctness_split | ].
  intros [l1 l2].
  destruct l2.
  - hoare_auto. 
    rewrite app_nil_r in H0. destruct H0.  split;auto.
    simpl in H1.
    destruct l1;[cbn;auto | ].
    destruct l1;[ | simpl in H1; lia].
    cbn. auto.
  - apply Hoare_stateless;intros.
    eapply Hoare_bind;[apply H| ].
    intros lp;simpl.
    apply Hoare_stateless;intros.
    eapply Hoare_bind;[apply H| ].
    intros lq;simpl.
    apply Hoare_stateless;intros.
    eapply Hoare_conseq_post.
    2: { apply functional_correctness_merge;try tauto. }
    destruct H0.
    destruct H1. destruct H2.
    intros lr ? [? ?].
    rewrite H0.
    rewrite H1, H2.
    tauto.
Qed.


