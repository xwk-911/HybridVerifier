Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import array_lemmas helper_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma zero_seen right:SeenRights right(Zeros right)=[].
Proof.
  unfold SeenRights;induction(Vertices right)as[|r tail IH];cbn[filter];[reflexivity|].
  rewrite zeros_at;exact IH.
Qed.
Lemma forall_nth {A}(P:A->Prop)xs i(default:A):
  Forall P xs->0<=i<Zlength xs->P(Znth i xs default).
Proof.
  intros H Hi;apply(proj1(Forall_forall _ _)H).
  unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma search_initial edges root right old:0<=root->0<=right->
  SearchState edges root right old(Zeros right)(Unseen right)[root][0][](-1).
Proof.
  intros Hroot Hright;constructor.
  - apply zeros_length;exact Hright.
  - unfold Zeros;induction(Z.to_nat right);constructor;auto.
  - apply unseen_length;exact Hright.
  - unfold Unseen;induction(Z.to_nat right);constructor;auto;lia.
  - intros r Hr;rewrite zero_seen;intros H;contradiction.
  - intros r Hr Hnot;unfold Unseen,Znth;apply nth_repeat.
  - rewrite zero_seen;intros r H;contradiction.
  - intros H;lia.
  - left;lia.
  - unfold Forest;rewrite zero_seen;intros x Hx.
    destruct Hx as[Hx|[r[Hr Hxr]]];[subst x|contradiction].
    exists [];split;[apply active_root;exact Hroot|constructor].
  - reflexivity.
  - constructor;[simpl;tauto|constructor].
  - constructor;[unfold Vertex;lia|constructor].
  - constructor;[apply reached_root|constructor].
  - constructor;[lia|constructor].
  - unfold FramesClosed;intros i Hi.
    rewrite Zlength_cons,Zlength_nil in Hi;assert(i=0)by lia;subst i.
    change(RowClosed edges(Zeros right)right root 0).
    unfold RowClosed;intros r Hr Hlt He;unfold Vertex in Hr;lia.
  - constructor.
  - intros x H;contradiction.
  - rewrite zero_seen;intros x Hx.
    destruct Hx as[Hx|[r[Hr Hxr]]];[subst x;left;simpl;auto|contradiction].
Qed.
Lemma search_top_values edges root right old seen parents stack next finished augment top:
  SearchState edges root right old seen parents stack next finished augment->
  Zlength stack=top->0<top->
  0<=Znth(top-1)stack 0<=root /\0<=Znth(top-1)next 0<=right.
Proof.
  intros Hstate Hlength Htop.
  pose proof(search_stack_valid _ _ _ _ _ _ _ _ _ _ Hstate)as Hvalid.
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hnext.
  pose proof(search_next_range _ _ _ _ _ _ _ _ _ _ Hstate)as Hrange.
  pose proof(forall_nth _ _ (top-1)0 Hvalid ltac:(lia))as Hx.
  pose proof(forall_nth _ _ (top-1)0 Hrange ltac:(lia))as Hr.
  unfold Vertex in Hx;split;[lia|exact Hr].
Qed.
Lemma row_store_next edges root right old seen parents stack next finished x r:
  RowState edges root right old seen parents stack next finished x r->
  RowOpen edges root right old seen parents stack
    (replace_Znth(Zlength next-1)(r+1)next)finished x r.
Proof.
  intros Hrow;pose proof Hrow as[Hs[Hpositive[Hx Hr]]].
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hs)as Hlength.
  unfold RowOpen;split.
  - assert(Hback:ScanNext(replace_Znth(Zlength next-1)(r+1)next)r=next).
    { unfold ScanNext;rewrite replace_length,replace_twice;rewrite <-Hr;apply replace_Znth_Znth. }
    rewrite Hback;exact Hrow.
  - rewrite replace_length;rewrite Znth_replace_Znth_Same by lia;reflexivity.
Qed.

Print Assumptions zero_seen.
Print Assumptions forall_nth.
Print Assumptions search_initial.
Print Assumptions search_top_values.
Print Assumptions row_store_next.
