Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import
  helper_lib array_lemmas search_array_lemmas search_next search_finish.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma prefix_nodup {A}(xs ys:list A):NoDup(xs++ys)->NoDup xs.
Proof.
  induction xs as[|x xs IH];intro H;[constructor|].
  inversion H;subst;constructor;[intro Hin;apply H2;apply in_or_app;auto|apply IH;assumption].
Qed.
Lemma split_last_Z (xs:list Z):0<Zlength xs->
  xs=sublist 0(Zlength xs-1)xs++[Znth(Zlength xs-1)xs 0].
Proof.
  intro Hpositive.
  pose proof(sublist_split 0(Zlength xs)(Zlength xs-1)xs ltac:(lia)ltac:(lia))as Hsplit.
  rewrite sublist_self in Hsplit by reflexivity.
  pose proof(sublist_single 0(Zlength xs-1)xs ltac:(lia))as Hlast.
  replace(Zlength xs-1+1)with(Zlength xs)in Hlast by lia.
  rewrite Hlast in Hsplit;exact Hsplit.
Qed.
Lemma search_pop_snoc edges root right old seen parents stack next finished x augment:
  SearchState edges root right old seen parents(stack++[x])(next++[right])finished augment->
  SearchState edges root right old seen parents stack next(x::finished)augment.
Proof.
  intros Hstate.
  pose proof(Zlength_nonneg stack)as Hsn.
  pose proof(Zlength_nonneg next)as Hnn.
  destruct Hstate as[Hsl Hsv Hpl Hpr Hpe Hpu Hsm Hsuccess Hflag Hforest Hlength Hnd Hvalid Hreached Hrange Hframes Hfr Hfc Hcover].
  rewrite !Zlength_app_cons in Hlength.
  assert(Hx:Reached root old(SeenRights right seen)x).
  { apply(proj1(Forall_forall _ _)Hreached);apply in_or_app;right;simpl;auto. }
  assert(Hclosed:RowClosed edges seen right x right).
  { pose proof(Hframes(Zlength stack)ltac:(rewrite Zlength_app_cons;lia))as Hlast.
    rewrite !app_Znth2 in Hlast by lia.
    replace(Zlength stack-Zlength stack)with 0 in Hlast by lia.
    replace(Zlength stack-Zlength next)with 0 in Hlast by lia;exact Hlast. }
  constructor;try assumption.
  - lia.
  - eapply prefix_nodup;exact Hnd.
  - apply Forall_app in Hvalid;tauto.
  - apply Forall_app in Hreached;tauto.
  - apply Forall_app in Hrange;tauto.
  - intros i Hi;pose proof(Hframes i ltac:(rewrite Zlength_app_cons;lia))as Hframe.
    rewrite !app_Znth1 in Hframe by lia;exact Hframe.
  - constructor;assumption.
  - intros y[Hy|Hy];[subst y;exact Hclosed|apply Hfc;exact Hy].
  - intros y Hy;destruct(Hcover y Hy)as[Hstack|Hdone].
    + apply in_app_iff in Hstack;destruct Hstack as[Hstack|Hlast];[left;exact Hstack|].
      right;simpl in *;tauto.
    + right;right;exact Hdone.
Qed.
Lemma row_pop edges root right old seen parents stack next finished x augment:
  RowResult edges root right old seen parents stack next finished x 0 augment->augment<0->
  SearchState edges root right old seen parents
    (sublist 0(Zlength stack-1)stack)(sublist 0(Zlength next-1)next)(x::finished)augment.
Proof.
  intros[Hstate Hrow]Hnegative.
  destruct(Hrow(conj eq_refl Hnegative))as[Hpositive[Hx Hr]].
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hlength.
  pose proof(split_last_Z stack Hpositive)as Hstack.
  pose proof(split_last_Z next ltac:(lia))as Hnext.
  rewrite Hx in Hstack;rewrite Hr in Hnext.
  rewrite Hstack,Hnext in Hstate at 1.
  eapply search_pop_snoc;exact Hstate.
Qed.

Print Assumptions prefix_nodup.
Print Assumptions split_last_Z.
Print Assumptions search_pop_snoc.
Print Assumptions row_pop.
