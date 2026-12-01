Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import helper_lib array_lemmas search_array_lemmas.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma forall_replace {A}(P:A->Prop)xs i value:
  Forall P xs->P value->Forall P(replace_Znth i value xs).
Proof.
  unfold replace_Znth;generalize(Z.to_nat i);induction xs as[|x xs IH];intros k Hfor Hvalue;destruct k;cbn[replace_nth];try constructor.
  - exact Hvalue.
  - inversion Hfor;assumption.
  - inversion Hfor;assumption.
  - inversion Hfor;subst;apply IH;assumption.
Qed.
Lemma seen_present right seen r:Vertex right r->Znth r seen 0=1->In r(SeenRights right seen).
Proof.
  intros Hr Hvalue;unfold SeenRights;apply filter_In;split.
  - apply vertex_in_vertices;exact Hr.
  - apply Z.eqb_eq;exact Hvalue.
Qed.
Lemma search_seen_nonzero edges root right old seen parents stack next finished augment r:
  SearchState edges root right old seen parents stack next finished augment->
  Vertex right r->Znth r seen 0<>0->In r(SeenRights right seen).
Proof.
  intros Hstate Hr Hnonzero.
  pose proof(search_seen_length _ _ _ _ _ _ _ _ _ _ Hstate)as Hlen.
  pose proof(search_seen_values _ _ _ _ _ _ _ _ _ _ Hstate)as Hbits.
  pose proof(forall_nth _ _ r 0 Hbits ltac:(unfold Vertex in Hr;lia))as Hbit.
  apply seen_present;[exact Hr|];cbv beta in Hbit;tauto.
Qed.
Lemma matrix_zero_absent left right edges matrix x r:
  Matrix left right edges matrix->Vertex left x->Vertex right r->
  Znth(x*right+r)matrix 0=0->~In(x,r)edges.
Proof.
  intros[Hlen Hmatrix]Hx Hr Hz Hin;specialize(Hmatrix x r Hx Hr).
  destruct(in_dec edge_dec(x,r)edges);[lia|contradiction].
Qed.
Lemma matrix_nonzero_present left right edges matrix x r:
  Matrix left right edges matrix->Vertex left x->Vertex right r->
  Znth(x*right+r)matrix 0<>0->In(x,r)edges.
Proof.
  intros[Hlen Hmatrix]Hx Hr Hz;specialize(Hmatrix x r Hx Hr).
  destruct(in_dec edge_dec(x,r)edges);[assumption|contradiction].
Qed.
Lemma search_set_next edges root right old seen parents stack next finished augment upto:
  SearchState edges root right old seen parents stack next finished augment->0<Zlength stack->
  0<=upto<=right->RowClosed edges seen right(Znth(Zlength stack-1)stack 0)upto->
  SearchState edges root right old seen parents stack
    (replace_Znth(Zlength next-1)upto next)finished augment.
Proof.
  intros Hstate Hpositive Hupto Hclosed.
  destruct Hstate as[Hsl Hsv Hpl Hpr Hpe Hpu Hsm Hsuccess Hflag Hforest Hlength Hnd Hvalid Hreached Hrange Hframes Hfr Hfc Hcover].
  constructor;try assumption.
  - rewrite replace_length;exact Hlength.
  - apply forall_replace;assumption.
  - intros i Hi;destruct(Z.eq_dec i(Zlength next-1))as[Heq|Hne].
    + subst i;rewrite Znth_replace_Znth_Same by lia;rewrite Hlength in Hclosed;exact Hclosed.
    + rewrite Znth_replace_Znth_Diff by lia;apply Hframes;exact Hi.
Qed.
Lemma row_open_complete edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->Vertex right r->
  RowClosed edges seen right x(r+1)->
  RowState edges root right old seen parents stack next finished x(r+1).
Proof.
  intros Hopen Hr Hclosed;pose proof Hopen as[[Hstate[Hpositive[Hx Hcursor]]]Hlast].
  assert(Hlastclosed:RowClosed edges seen right(Znth(Zlength stack-1)stack 0)(r+1))by(rewrite Hx;exact Hclosed).
  pose proof(search_set_next edges root right old seen parents stack(ScanNext next r)finished(-1)(r+1)
    Hstate Hpositive ltac:(unfold Vertex in Hr;lia)Hlastclosed)as Hnew.
  assert(Hnormalize:replace_Znth(Zlength(ScanNext next r)-1)(r+1)(ScanNext next r)=next).
  { unfold ScanNext;rewrite replace_length,replace_twice;rewrite <-Hlast;apply replace_Znth_Znth. }
  rewrite Hnormalize in Hnew.
  unfold RowState;split;[exact Hnew|split;[exact Hpositive|split;assumption]].
Qed.
Lemma row_skip edges root right old seen parents stack next finished x r:
  RowOpen edges root right old seen parents stack next finished x r->Vertex right r->
  (~In(x,r)edges\/In r(SeenRights right seen))->
  RowState edges root right old seen parents stack next finished x(r+1).
Proof.
  intros Hopen Hr Hskip;pose proof Hopen as[[Hstate[Hpositive[Hx Hcursor]]]Hlast].
  pose proof(search_stack_lengths _ _ _ _ _ _ _ _ _ _ Hstate)as Hlength.
  pose proof(search_frames_closed _ _ _ _ _ _ _ _ _ _ Hstate)as Hframes.
  pose proof(Hframes(Zlength stack-1)ltac:(lia))as Hchecked.
  assert(Hold:RowClosed edges seen right x r).
  { replace x with(Znth(Zlength stack-1)stack 0)by exact Hx.
    replace r with(Znth(Zlength(ScanNext next r)-1)(ScanNext next r)0)by exact Hcursor.
    replace(Zlength(ScanNext next r)-1)with(Zlength stack-1)by lia;exact Hchecked. }
  apply row_open_complete;[exact Hopen|exact Hr|].
  intros s Hs Hlt He;destruct(Z_lt_ge_dec s r)as[Hbefore|Hnow].
  - apply Hold;assumption.
  - assert(s=r)by lia;subst s;destruct Hskip as[Hnot|Hseen];[contradiction|exact Hseen].
Qed.

Print Assumptions forall_replace.
Print Assumptions seen_present.
Print Assumptions search_seen_nonzero.
Print Assumptions matrix_zero_absent.
Print Assumptions matrix_nonzero_present.
Print Assumptions search_set_next.
Print Assumptions row_open_complete.
Print Assumptions row_skip.
