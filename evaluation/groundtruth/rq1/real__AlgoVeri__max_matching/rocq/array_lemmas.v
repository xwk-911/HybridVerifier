(* Rectangular versions of the standard dense-graph list/matrix arguments.
   All dependencies are case local; left and right dimensions stay separate. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.max_matching.rocq Require Import helper_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma zeros_length n:0<=n->Zlength(Zeros n)=n.
Proof. intros H;unfold Zeros;rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma zeros_at n i:Znth i(Zeros n)0=0.
Proof. unfold Zeros,Znth;apply nth_repeat. Qed.
Lemma unseen_length n:0<=n->Zlength(Unseen n)=n.
Proof. intros H;unfold Unseen;rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma unseen_at n i:0<=i<n->Znth i(Unseen n)0 = -1.
Proof. intros H;unfold Unseen;apply Znth_repeat_lt;lia. Qed.
Lemma unseen_step i:0<=i->Unseen i++[-1]=Unseen(i+1).
Proof. intros H;unfold Unseen;replace(Z.to_nat(i+1))with(Z.to_nat i+1)%nat by lia;rewrite repeat_app;reflexivity. Qed.
Lemma replace_length {A}(xs:list A)i value:Zlength(replace_Znth i value xs)=Zlength xs.
Proof.
  unfold replace_Znth;rewrite !Zlength_correct;f_equal.
  generalize(Z.to_nat i);induction xs as[|x xs IH];intros k;destruct k;cbn[replace_nth length];try reflexivity.
  f_equal;apply IH.
Qed.
Lemma nth_vertex n xs i:Forall(Vertex n)xs->0<=i<Zlength xs->Vertex n(Znth i xs 0).
Proof.
  intros H Hi;rewrite Forall_forall in H;apply H.
  unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma input_edge_bounds left right us vs i:Inputs left right us vs->0<=i<Zlength us->
  Vertex left(Znth i us 0)/\Vertex right(Znth i vs 0).
Proof. intros[Hlen[Hu Hv]]Hi;split;[apply nth_vertex|apply nth_vertex];try assumption;lia. Qed.
Lemma inputs_graph_wf left right us vs:Inputs left right us vs->GraphWF left right(GraphEdges us vs).
Proof.
  intros[Hlen[Hu Hv]];apply Forall_forall;intros[x r]Hin.
  unfold GraphEdges in Hin;apply in_combine_l in Hin as Hx;apply in_combine_r in Hin as Hr.
  split;[apply(proj1(Forall_forall _ _)Hu)|apply(proj1(Forall_forall _ _)Hv)];assumption.
Qed.
Lemma matrix_index left right x r:Vertex left x->Vertex right r->0<=x*right+r<left*right.
Proof. unfold Vertex;intros;nia. Qed.
Lemma matrix_index_injective left right x r a b:
  Vertex left x->Vertex right r->Vertex left a->Vertex right b->
  (x*right+r=a*right+b<->x=a/\r=b).
Proof.
  unfold Vertex;intros Hx Hr Ha Hb;split;[intro Heq|intros[-> ->];reflexivity].
  assert(Hxa:x=a)by(destruct(Z.lt_trichotomy x a)as[Hlt|[He|Hgt]];[nia|assumption|nia]).
  subst x;split;[reflexivity|lia].
Qed.
Lemma firstn_snoc(xs:list Z)k:(k<length xs)%nat->firstn(S k)xs=firstn k xs++[nth k xs 0].
Proof.
  revert xs;induction k as[|k IH];intros xs H;destruct xs;cbn[length]in H;try lia;[reflexivity|].
  cbn[firstn nth app];f_equal;apply IH;lia.
Qed.
Lemma prefix_snoc(xs:list Z)i:0<=i<Zlength xs->sublist 0(i+1)xs=sublist 0 i xs++[Znth i xs 0].
Proof.
  intros Hi;unfold sublist,Znth;cbn[skipn];replace(Z.to_nat(i+1))with(S(Z.to_nat i))by lia.
  apply firstn_snoc;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma combine_snoc(us vs:list Z)a b:length us=length vs->combine(us++[a])(vs++[b])=combine us vs++[(a,b)].
Proof.
  revert vs;induction us as[|u us IH];intros vs H;destruct vs;cbn[length]in H;try discriminate;[reflexivity|].
  cbn[app combine];f_equal;apply IH;lia.
Qed.
Lemma edge_prefix_snoc us vs i:Zlength us=Zlength vs->0<=i<Zlength us->
  GraphEdges(sublist 0(i+1)us)(sublist 0(i+1)vs)=
  GraphEdges(sublist 0 i us)(sublist 0 i vs)++[(Znth i us 0,Znth i vs 0)].
Proof.
  intros Hlen Hi;unfold GraphEdges;rewrite !prefix_snoc by lia;apply combine_snoc.
  change(length(firstn(Z.to_nat i)us)=length(firstn(Z.to_nat i)vs)).
  rewrite !length_firstn;rewrite !Zlength_correct in Hlen.
  assert(Hnat:length us=length vs)by lia;rewrite Hnat;reflexivity.
Qed.
Lemma prefix_complete(xs:list Z):sublist 0(Zlength xs)xs=xs.
Proof. unfold sublist;cbn[skipn];rewrite Zlength_correct,Nat2Z.id,firstn_all;reflexivity. Qed.
Lemma build_initial left right us vs:0<=left->0<=right->BuildState left right us vs 0(Zeros(left*right)).
Proof.
  intros Hl Hr;unfold BuildState,GraphEdges,sublist;cbn[firstn skipn combine];split.
  - apply zeros_length;nia.
  - intros x r Hx Hy;rewrite zeros_at;reflexivity.
Qed.
Lemma edge_value_away edges a b x r:(x,r)<>(a,b)->
  (if in_dec edge_dec(x,r)(edges++[(a,b)])then(1:Z)else 0)=
  (if in_dec edge_dec(x,r)edges then 1 else 0).
Proof.
  intro Hne;destruct(in_dec edge_dec(x,r)(edges++[(a,b)]))as[Hnew|Hnew];
    destruct(in_dec edge_dec(x,r)edges)as[Hold|Hold];auto.
  - apply in_app_iff in Hnew;destruct Hnew as[Hnew|Hnew];[contradiction|].
    simpl in Hnew;intuition congruence.
  - exfalso;apply Hnew;apply in_or_app;left;exact Hold.
Qed.
Lemma matrix_add_edge left right edges values a b:Matrix left right edges values->
  Vertex left a->Vertex right b->
  Matrix left right(edges++[(a,b)])(replace_Znth(a*right+b)1 values).
Proof.
  intros[Hlen Hvalues]Ha Hb;split;[rewrite replace_length;exact Hlen|].
  intros x r Hx Hr.
  assert(Hab:0<=a*right+b<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
  assert(Hxr:0<=x*right+r<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
  destruct(edge_dec(x,r)(a,b))as[Heq|Hne].
  - inversion Heq;subst;rewrite Znth_replace_Znth_Same by assumption.
    destruct(in_dec edge_dec(a,b)(edges++[(a,b)]));[reflexivity|].
    exfalso;apply n;apply in_or_app;right;simpl;auto.
  - assert(Hidx:a*right+b<>x*right+r).
    { intro Heq;assert(Heq':x*right+r=a*right+b)by lia.
      apply(matrix_index_injective left right x r a b Hx Hr Ha Hb)in Heq'.
      destruct Heq';subst;contradiction. }
    rewrite(Znth_replace_Znth_Diff 0 values(a*right+b)(x*right+r)1 Hab Hxr Hidx).
    rewrite edge_value_away by exact Hne;apply Hvalues;assumption.
Qed.
Lemma build_step left right us vs i matrix:Inputs left right us vs->0<=i<Zlength us->
  BuildState left right us vs i matrix->
  BuildState left right us vs(i+1)(replace_Znth(Znth i us 0*right+Znth i vs 0)1 matrix).
Proof.
  intros Hin Hi Hm;pose proof(input_edge_bounds _ _ _ _ _ Hin Hi)as[Hu Hv].
  unfold BuildState in *;rewrite edge_prefix_snoc by(destruct Hin;assumption).
  apply matrix_add_edge;assumption.
Qed.
Lemma build_complete left right us vs matrix:Inputs left right us vs->
  (BuildState left right us vs(Zlength us)matrix<->Matrix left right(GraphEdges us vs)matrix).
Proof.
  intros[Hlen _];unfold BuildState;rewrite(prefix_complete us);rewrite Hlen;rewrite prefix_complete;tauto.
Qed.
Lemma rarray_empty right:0<=right->RArray right(Unseen right)[].
Proof.
  intro Hr;split;[apply unseen_length;exact Hr|].
  intros r H;rewrite unseen_at by exact H;reflexivity.
Qed.
Lemma outer_initial left right us vs matrix:0<=right->Inputs left right us vs->
  BuildState left right us vs(Zlength us)matrix->OuterState left right us vs 0 0 matrix(Unseen right).
Proof.
  intros Hr Hin Hm;split;[apply(proj1(build_complete _ _ _ _ _ Hin));exact Hm|].
  exists [];split;[apply empty_prefix_maximum|split;[apply rarray_empty;exact Hr|reflexivity]].
Qed.
Lemma outer_build left right us vs root result matrix values:Inputs left right us vs->
  OuterState left right us vs root result matrix values->BuildState left right us vs(Zlength us)matrix.
Proof. intros Hin[Hm _];apply(proj2(build_complete _ _ _ _ _ Hin));exact Hm. Qed.
Lemma outer_open left right us vs root result matrix values:
  OuterState left right us vs root result matrix values->
  exists pairs,OldState left right us vs root result matrix values pairs.
Proof. intros[Hm[pairs[Hmax[Hr Hcount]]]];exists pairs;unfold OldState;auto. Qed.
Lemma outer_answer left right us vs result matrix values:
  OuterState left right us vs left result matrix values->Answer left right us vs result.
Proof.
  intros[Hm[pairs[Hmax[Hr Hcount]]]];unfold Answer;rewrite Hcount;apply maximum_answer;exact Hmax.
Qed.
Lemma outer_advance_failed left right us vs root result matrix values old:
  OldState left right us vs root result matrix values old->
  Maximum(GraphEdges us vs)(root+1)right old->
  OuterState left right us vs(root+1)result matrix values.
Proof. intros[Hm[Hmax[Ha Hcount]]]Hnew;split;[exact Hm|exists old;auto]. Qed.
Lemma augment_initial edges root right old path parents values augment:
  RArray right values old->SuccessPath edges root right old parents augment path->
  AugmentState edges root right old path path [] parents values augment.
Proof.
  intros Ha Hsuccess;pose proof Hsuccess as[Hm[Halt[Hp Hlast]]].
  unfold AugmentState;split;[rewrite Hlast;exact Hsuccess|].
  split;[rewrite app_nil_r;reflexivity|split;[exact Ha|symmetry;exact Hlast]].
Qed.
Lemma replace_twice {A}(xs:list A)i a b:
  replace_Znth i a(replace_Znth i b xs)=replace_Znth i a xs.
Proof.
  unfold replace_Znth;generalize(Z.to_nat i);induction xs as[|x xs IH];intro n;destruct n;cbn[replace_nth];auto.
  f_equal;apply IH.
Qed.
Lemma scan_initial target:ScannedTarget target 0 (-1).
Proof.
  unfold ScannedTarget;destruct(Z.leb 0 target)eqn:Hnon;[|reflexivity].
  apply Z.leb_le in Hnon;assert(Hlt:Z.ltb target 0=false)by(apply Z.ltb_ge;lia);rewrite Hlt;reflexivity.
Qed.
Lemma scan_hit right values x target upto:
  UniqueLeft right values x target->0<=upto<right->Znth upto values 0=x->
  ScannedTarget target(upto+1)upto.
Proof.
  intros[Ht[Hrange Hunique]]Hu Hhit.
  apply(proj1(Hunique upto Hu))in Hhit;subst target;unfold ScannedTarget.
  assert(Hn:Z.leb 0 upto=true)by(apply Z.leb_le;lia).
  assert(Hl:Z.ltb upto(upto+1)=true)by(apply Z.ltb_lt;lia);rewrite Hn,Hl;reflexivity.
Qed.
Lemma scan_miss right values x target upto next:
  UniqueLeft right values x target->0<=upto<right->Znth upto values 0<>x->
  ScannedTarget target upto next->ScannedTarget target(upto+1)next.
Proof.
  intros[Ht[Hrange Hunique]]Hu Hmiss Hscan.
  assert(Hne:upto<>target)by(intro Heq;apply Hmiss;apply(proj2(Hunique upto Hu));exact Heq).
  unfold ScannedTarget in *.
  assert(Heq:Z.ltb target(upto+1)=Z.ltb target upto).
  { destruct(Z.ltb target(upto+1))eqn:Hnew;destruct(Z.ltb target upto)eqn:Hold;auto;
      apply Z.ltb_lt in Hnew||apply Z.ltb_ge in Hnew;
      apply Z.ltb_lt in Hold||apply Z.ltb_ge in Hold;lia. }
  rewrite Heq;exact Hscan.
Qed.
Lemma scan_complete right values x target next:0<=right->UniqueLeft right values x target->
  ScannedTarget target right next->next=target.
Proof.
  intros Hr[Ht[Hrange Hunique]]Hscan;unfold ScannedTarget in Hscan.
  destruct(Z.eq_dec target(-1))as[->|Hne].
  - exact Hscan.
  - assert(Hnn:Z.leb 0 target=true)by(apply Z.leb_le;lia).
    assert(Hlt:Z.ltb target right=true)by(apply Z.ltb_lt;lia).
    rewrite Hnn,Hlt in Hscan;exact Hscan.
Qed.

Print Assumptions zeros_length.
Print Assumptions zeros_at.
Print Assumptions unseen_length.
Print Assumptions unseen_at.
Print Assumptions unseen_step.
Print Assumptions replace_length.
Print Assumptions nth_vertex.
Print Assumptions input_edge_bounds.
Print Assumptions inputs_graph_wf.
Print Assumptions matrix_index.
Print Assumptions matrix_index_injective.
Print Assumptions firstn_snoc.
Print Assumptions prefix_snoc.
Print Assumptions combine_snoc.
Print Assumptions edge_prefix_snoc.
Print Assumptions prefix_complete.
Print Assumptions build_initial.
Print Assumptions edge_value_away.
Print Assumptions matrix_add_edge.
Print Assumptions build_step.
Print Assumptions build_complete.
Print Assumptions rarray_empty.
Print Assumptions outer_initial.
Print Assumptions outer_build.
Print Assumptions outer_open.
Print Assumptions outer_answer.
Print Assumptions outer_advance_failed.
Print Assumptions augment_initial.
Print Assumptions replace_twice.
Print Assumptions scan_initial.
Print Assumptions scan_hit.
Print Assumptions scan_miss.
Print Assumptions scan_complete.
