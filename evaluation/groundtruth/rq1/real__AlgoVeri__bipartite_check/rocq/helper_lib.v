Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import PVbenchAlgoVeri.AlgoVeri.bipartite_check.rocq.spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma vertices_in n v:0<=n->(In v(Vertices n)<->Vertex n v).
Proof.
 intros Hn. unfold Vertices,Vertex. rewrite in_map_iff. split.
 - intros[i[<- Hi]]. apply in_seq in Hi.
   assert(Hconv:Z.of_nat(Z.to_nat n)=n)by(apply Z2Nat.id;lia). lia.
 - intros Hv. exists(Z.to_nat v). split;[apply Z2Nat.id;lia|].
   apply in_seq. split;[lia|]. apply Nat2Z.inj_lt. rewrite !Z2Nat.id by lia. lia.
Qed.


Lemma map_nat_nodup xs:NoDup xs->NoDup(map Z.of_nat xs).
Proof.
 intros H. induction H as[|x xs Hnot Hnd IH];cbn[map];constructor;[|assumption].
 intros Hin. apply in_map_iff in Hin. destruct Hin as[y[Heq Hy]].
 apply Nat2Z.inj in Heq. subst y. contradiction.
Qed.


Lemma vertices_nodup n:NoDup(Vertices n).
Proof. unfold Vertices. apply map_nat_nodup. apply seq_NoDup. Qed.


Lemma vertices_length n:0<=n->Zlength(Vertices n)=n.
Proof.
 intros Hn. unfold Vertices. rewrite Zlength_correct,length_map,length_seq.
 apply Z2Nat.id;lia.
Qed.


Lemma neighbors_member edges u v:In v(Neighbors edges u)<->Edge edges u v.
Proof.
 unfold Neighbors,Edge. rewrite in_map_iff. split.
 - intros[[a b][Heq Hin]]. apply filter_In in Hin. destruct Hin as[Hin Htest].
   cbn[fst snd]in Heq,Htest. apply Z.eqb_eq in Htest. subst a b. assumption.
 - intros Hin. exists(u,v). split;[reflexivity|]. apply filter_In.
   split;[assumption|cbn[fst];apply Z.eqb_refl].
Qed.


Lemma combine_members(us vs:list Z)u v:In(u,v)(combine us vs)->In u us /\In v vs.
Proof.
 revert vs. induction us as[|a us IH];intros vs Hin;[contradiction|].
 destruct vs as[|b vs];[contradiction|]. cbn[combine In]in Hin.
 destruct Hin as[Heq|Hin].
 - inversion Heq;subst. split;left;reflexivity.
 - destruct(IH vs Hin)as[Hu Hv]. split;right;assumption.
Qed.


Lemma inputs_graph_wf n us vs:Inputs n us vs->GraphWF n(GraphEdges us vs).
Proof.
 intros[_[Hu Hv]]u v He. unfold Edge,GraphEdges in He. apply combine_members in He.
 destruct He as[Hinu Hinv]. rewrite Forall_forall in Hu,Hv. split;[apply Hu|apply Hv];assumption.
Qed.


Lemma bounded_queue_room n queue v:0<=n->NoDup queue->Forall(Vertex n)queue->
 Vertex n v->~In v queue->Zlength queue<n.
Proof.
 intros Hn Hnd Hvalid Hv Hnot.
 assert(Hnew:NoDup(v::queue))by(constructor;assumption).
 assert(Hi:incl(v::queue)(Vertices n)).
 { intros x[<-|Hx];apply vertices_in;[assumption|assumption|assumption|].
   rewrite Forall_forall in Hvalid. apply Hvalid;assumption. }
 pose proof(NoDup_incl_length Hnew Hi)as Hlen.
 pose proof(vertices_length n Hn)as Hvertices. rewrite Zlength_correct in Hvertices|-*.
 cbn[length]in Hlen. lia.
Qed.


Lemma zeros_step i:0<=i->Zeros i++[0]=Zeros(i+1).
Proof.
 intros Hi. unfold Zeros. replace(Z.to_nat(i+1))with(Z.to_nat i+1)%nat by lia.
 rewrite repeat_app. reflexivity.
Qed.


Lemma zeros_length n:0<=n->Zlength(Zeros n)=n.
Proof. intros Hn. unfold Zeros. rewrite Zlength_correct,repeat_length,Z2Nat.id by lia. reflexivity. Qed.


Lemma zeros_at n i:Znth i(Zeros n)0=0.
Proof. unfold Zeros,Znth. apply nth_repeat. Qed.


Lemma replace_length{A}(xs:list A)i value:Zlength(replace_Znth i value xs)=Zlength xs.
Proof.
 unfold replace_Znth. rewrite !Zlength_correct. f_equal.
 generalize(Z.to_nat i). induction xs as[|x xs IH];intros k;destruct k;cbn[replace_nth length];try reflexivity.
 f_equal;apply IH.
Qed.


Lemma nth_vertex n xs i:Forall(Vertex n)xs->0<=i<Zlength xs->Vertex n(Znth i xs 0).
Proof.
 intros Hvalid Hi. rewrite Forall_forall in Hvalid. apply Hvalid.
 unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia.
Qed.


Lemma input_edge_bounds n us vs i:Inputs n us vs->0<=i<Zlength us->
 Vertex n(Znth i us 0) /\Vertex n(Znth i vs 0).
Proof.
 intros[Hlen[Hu Hv]]Hi. split;[apply nth_vertex|apply nth_vertex];try assumption;lia.
Qed.


Lemma matrix_index n x y:Vertex n x->Vertex n y->0<=x*n+y<n*n.
Proof. unfold Vertex. intros Hx Hy. nia. Qed.


Lemma matrix_index_injective n x y a b:
 Vertex n x->Vertex n y->Vertex n a->Vertex n b->
 (x*n+y=a*n+b<->x=a /\y=b).
Proof.
 unfold Vertex. intros Hx Hy Ha Hb. split;[intros Heq|intros[-> ->];reflexivity].
 assert(Hxa:x=a)by(destruct(Z.lt_trichotomy x a)as[Hlt|[He|Hgt]];[nia|assumption|nia]).
 subst x;split;[reflexivity|lia].
Qed.


Lemma firstn_snoc(xs:list Z)k:(k<length xs)%nat->
 firstn(S k)xs=firstn k xs++[nth k xs 0].
Proof.
 revert xs. induction k as[|k IH];intros xs Hk;destruct xs;cbn[length]in Hk;try lia.
 - reflexivity.
 - cbn[firstn nth app]. f_equal. apply IH;lia.
Qed.


Lemma prefix_snoc(xs:list Z)i:0<=i<Zlength xs->
 sublist 0(i+1)xs=sublist 0 i xs++[Znth i xs 0].
Proof.
 intros Hi. unfold sublist,Znth. cbn[skipn]. replace(Z.to_nat(i+1))with(S(Z.to_nat i))by lia.
 apply firstn_snoc. rewrite Zlength_correct in Hi. lia.
Qed.


Lemma combine_snoc(us vs:list Z)a b:length us=length vs->
 combine(us++[a])(vs++[b])=combine us vs++[(a,b)].
Proof.
 revert vs. induction us as[|u us IH];intros vs Hlen;destruct vs;cbn[length]in Hlen;try discriminate;[reflexivity|].
 cbn[app combine]. f_equal. apply IH;lia.
Qed.


Lemma edge_prefix_snoc us vs i:Zlength us=Zlength vs->0<=i<Zlength us->
 EdgePrefix us vs(i+1)=EdgePrefix us vs i++[(Znth i us 0,Znth i vs 0)].
Proof.
 intros Hlen Hi. unfold EdgePrefix,GraphEdges. rewrite !prefix_snoc by lia.
 apply combine_snoc. change(length(firstn(Z.to_nat i)us)=length(firstn(Z.to_nat i)vs)). rewrite !length_firstn.
 rewrite !Zlength_correct in Hlen. assert(Hnat:length us=length vs)by lia. rewrite Hnat;reflexivity.
Qed.


Lemma edge_snoc edges a b u v:Edge(edges++[(a,b)])u v<->Edge edges u v \/(u=a /\v=b).
Proof. unfold Edge. rewrite in_app_iff. cbn[In]. intuition congruence. Qed.


Definition EdgeFlag(edges:list(Z*Z))(u v:Z):bool:=if in_dec pair_eq_dec(u,v)edges then true else false.


Lemma flag_true edges u v:EdgeFlag edges u v=true<->Edge edges u v.
Proof. unfold EdgeFlag,Edge. destruct(in_dec pair_eq_dec(u,v)edges);intuition congruence. Qed.


Lemma bool_true_ext a b:(a=true<->b=true)->a=b.
Proof. destruct a,b;intros;intuition congruence. Qed.


Lemma flag_snoc edges a b u v:EdgeFlag(edges++[(a,b)])u v=
 orb(EdgeFlag edges u v)(andb(Z.eqb u a)(Z.eqb v b)).
Proof.
 apply bool_true_ext. rewrite Bool.orb_true_iff,Bool.andb_true_iff,!Z.eqb_eq,!flag_true,edge_snoc. tauto.
Qed.


Lemma flag_snoc_away edges a b u v:u<>a \/v<>b->
 EdgeFlag(edges++[(a,b)])u v=EdgeFlag edges u v.
Proof.
 intros H. rewrite flag_snoc.
 assert(Hno:andb(Z.eqb u a)(Z.eqb v b)=false).
 { apply Bool.andb_false_iff. destruct H as[H|H];[left|right];apply Z.eqb_neq;assumption. }
 rewrite Hno,Bool.orb_false_r. reflexivity.
Qed.


Lemma flag_snoc_present edges a b:Edge edges a b->forall u v,
 EdgeFlag(edges++[(a,b)])u v=EdgeFlag edges u v.
Proof.
 intros He u v. apply bool_true_ext. rewrite !flag_true,edge_snoc.
 split;[intros[H|[-> ->]];assumption|tauto].
Qed.


Lemma flag_value edges u v:(if in_dec pair_eq_dec(u,v)edges then (1:Z)else 0)=
 (if EdgeFlag edges u v then 1 else 0).
Proof. unfold EdgeFlag. destruct(in_dec pair_eq_dec(u,v)edges);reflexivity. Qed.


Lemma matrix_add_edge n edges values a b:Matrix n edges values->Vertex n a->Vertex n b->
 Matrix n(edges++[(a,b)])(replace_Znth(a*n+b)1 values).
Proof.
 intros[Hlen Hvalues]Ha Hb. split;[rewrite replace_length;assumption|].
 intros x y Hx Hy.
 assert(Hab:0<=a*n+b<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
 assert(Hxy:0<=x*n+y<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
 rewrite flag_value.
 destruct(pair_eq_dec(x,y)(a,b))as[Heq|Hne].
 - inversion Heq;subst. rewrite Znth_replace_Znth_Same by assumption.
   assert(Hflag:EdgeFlag(edges++[(a,b)])a b=true)by(apply flag_true;apply edge_snoc;right;split;reflexivity).
   rewrite Hflag. reflexivity.
 - assert(Haway:x<>a \/y<>b)by(destruct(Z.eq_dec x a), (Z.eq_dec y b);intuition congruence).
   assert(Hidx:a*n+b<>x*n+y).
   { intros Heq. assert(Heq2:x*n+y=a*n+b)by lia. apply(matrix_index_injective n x y a b Hx Hy Ha Hb)in Heq2. destruct Heq2;subst;contradiction. }
   rewrite(Znth_replace_Znth_Diff 0 values(a*n+b)(x*n+y)1 Hab Hxy Hidx).
   rewrite flag_snoc_away by assumption. rewrite <-flag_value. apply Hvalues;assumption.
Qed.


Lemma matrix_redundant_edge n edges values a b:Matrix n edges values->Edge edges a b->
 Matrix n(edges++[(a,b)])values.
Proof.
 intros[Hlen Hvalues]He. split;[assumption|]. intros x y Hx Hy.
 rewrite flag_value.
 rewrite flag_snoc_present by assumption. rewrite <-flag_value. apply Hvalues;assumption.
Qed.


Lemma matrix_zero_absent n edges values a b:Matrix n edges values->Vertex n a->Vertex n b->
 Znth(a*n+b)values 0=0->~Edge edges a b.
Proof.
 intros[_ Hvalues]Ha Hb Hz He. specialize(Hvalues a b Ha Hb).
 destruct(in_dec pair_eq_dec(a,b)edges);unfold Edge in He;[lia|contradiction].
Qed.


Lemma matrix_nonzero_present n edges values a b:Matrix n edges values->Vertex n a->Vertex n b->
 Znth(a*n+b)values 0<>0->Edge edges a b.
Proof.
 intros[_ Hvalues]Ha Hb Hz. specialize(Hvalues a b Ha Hb).
 destruct(in_dec pair_eq_dec(a,b)edges);[assumption|lia].
Qed.


Lemma prefix_complete(xs:list Z):sublist 0(Zlength xs)xs=xs.
Proof. unfold sublist. change(firstn(Z.to_nat(Zlength xs))xs=xs). rewrite Zlength_correct,Nat2Z.id. apply firstn_all. Qed.


Lemma edge_prefix_complete us vs count:Zlength us=Zlength vs->count=Zlength us->
 EdgePrefix us vs count=GraphEdges us vs.
Proof.
 intros Hlen Hcount. unfold EdgePrefix. subst count. rewrite prefix_complete.
 rewrite Hlen,prefix_complete. reflexivity.
Qed.


Lemma bounded_list_size n queue:0<=n->NoDup queue->Forall(Vertex n)queue->Zlength queue<=n.
Proof.
 intros Hn Hnd Hvalid. assert(Hincl:incl queue(Vertices n)).
 { intros v Hv. apply vertices_in;[assumption|]. rewrite Forall_forall in Hvalid;apply Hvalid;assumption. }
 pose proof(NoDup_incl_length Hnd Hincl)as Hlen. pose proof(vertices_length n Hn)as Htotal.
 rewrite Zlength_correct in Htotal|-*. lia.
Qed.


Lemma znth_append_before queue v index:0<=index<Zlength queue->Znth index(queue++[v])0=Znth index queue 0.
Proof. intros Hi. unfold Znth. rewrite app_nth1;[reflexivity|rewrite Zlength_correct in Hi;lia]. Qed.


Lemma queue_index queue value:In value queue->exists i,0<=i<Zlength queue /\Znth i queue 0=value.
Proof.
 intros Hin. apply In_nth with(d:=0)in Hin. destruct Hin as[k[Hk Hnth]]. exists(Z.of_nat k).
 split;[rewrite Zlength_correct;lia|]. unfold Znth;rewrite Nat2Z.id;assumption.
Qed.

Lemma unseen_length n:0<=n->Zlength(Unseen n)=n.
Proof. intros Hn. unfold Unseen. rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity. Qed.

Lemma unseen_at n i:0<=i<n->Znth i(Unseen n)0= -1.
Proof. intros Hi. unfold Unseen;apply Znth_repeat_lt;lia. Qed.

Lemma unseen_step i:0<=i->Unseen i++[-1]=Unseen(i+1).
Proof. intros Hi. unfold Unseen. replace(Z.to_nat(i+1))with(Z.to_nat i+1)%nat by lia. rewrite repeat_app;reflexivity. Qed.

Lemma queue_nth_member queue i:0<=i<Zlength queue->In(Znth i queue 0)queue.
Proof. intros Hi;unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia. Qed.

Lemma sym_edge edges u v:Edge(SymEdges edges)u v<->Edge edges u v \/Edge edges v u.
Proof.
 unfold SymEdges,Edge;rewrite in_flat_map. split.
 - intros[[a b][Hin Hpair]]. cbn[fst snd]in Hpair.
   destruct Hpair as[He|[He|Hfalse]];try contradiction;inversion He;subst;tauto.
 - intros[Hin|Hin];[exists(u,v)|exists(v,u)];split;try assumption;cbn[fst snd In];intuition congruence.
Qed.
Lemma sym_edge_symmetric edges u v:Edge(SymEdges edges)u v->Edge(SymEdges edges)v u.
Proof. rewrite !sym_edge;tauto. Qed.
Lemma sym_graph_wf n edges:GraphWF n edges->GraphWF n(SymEdges edges).
Proof. intros Hwf u v He;apply sym_edge in He;destruct He as[He|He];[apply Hwf;assumption|destruct(Hwf v u He);tauto]. Qed.
Lemma proper_sym n edges bits:Proper n(SymEdges edges)bits<->Proper n edges bits.
Proof.
 split;intros[Hlen Hproper];split;[assumption| |assumption|].
 - intros u v He;apply Hproper;apply sym_edge;tauto.
 - intros u v He;apply sym_edge in He;destruct He as[He|He];[apply Hproper;assumption|].
   destruct(Hproper v u He)as[Hv[Hu Hne]];split;[assumption|];split;[assumption|congruence].
Qed.
Lemma bipartite_sym n edges:Bipartite n(SymEdges edges)<->Bipartite n edges.
Proof. split;intros[bits Hbits];exists bits;apply proper_sym;assumption. Qed.
Lemma bits_length n f:0<=n->Zlength(BitsFrom n f)=n.
Proof. intros Hn;unfold BitsFrom;rewrite Zlength_correct,length_map,<-Zlength_correct;apply vertices_length;assumption. Qed.
Lemma bits_at n f v:Vertex n v->Znth v(BitsFrom n f)false=f v.
Proof.
 intros Hv;unfold Vertex in Hv. unfold BitsFrom,Vertices,Znth;rewrite map_map.
 rewrite(map_nth_len nat bool(fun i=>f(Z.of_nat i))(seq 0(Z.to_nat n))(Z.to_nat v)false 0%nat)by(rewrite length_seq;lia).
 rewrite seq_nth by lia. cbn[Nat.add]. rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma code_injective a b:ColorCode a=ColorCode b->a=b.
Proof. destruct a,b;cbn[ColorCode];intros;try reflexivity;lia. Qed.
Lemma code_opposite a b:a<>b->ColorCode b=1-ColorCode a.
Proof. destruct a,b;cbn[ColorCode];intros;try contradiction;reflexivity. Qed.
Lemma code_range bit:0<=ColorCode bit<=1.
Proof. destruct bit;cbn[ColorCode];lia. Qed.
Lemma color_boolean value:0<=value<=1->ColorCode(Z.eqb value 1)=value.
Proof. intros H. destruct(Z.eqb_spec value 1)as[->|Hne];cbn[ColorCode];lia. Qed.
Lemma paint_same n colors y value:ColorRange n colors->Vertex n y->Znth y(Paint colors y value)0=value.
Proof. intros[Hlen Hr]Hy;unfold Paint;rewrite Znth_replace_Znth_Same by(unfold Vertex in Hy;lia);reflexivity. Qed.
Lemma paint_away n colors y value v:ColorRange n colors->Vertex n y->Vertex n v->v<>y->
 Znth v(Paint colors y value)0=Znth v colors 0.
Proof. intros[Hlen Hr]Hy Hv Hne;unfold Paint;rewrite Znth_replace_Znth_Diff by(unfold Vertex in *;lia);reflexivity. Qed.
Lemma paint_range n colors y value:ColorRange n colors->Vertex n y->0<=value<=1->ColorRange n(Paint colors y value).
Proof.
 intros Hrange Hy Hvalue. pose proof Hrange as[Hlen Hr]. split;[unfold Paint;rewrite replace_length;assumption|].
 intros v Hv;destruct(Z.eq_dec v y)as[->|Hne].
 - rewrite(paint_same n colors y value Hrange Hy);lia.
 - rewrite(paint_away n colors y value v Hrange Hy Hv Hne);apply Hr;assumption.
Qed.
Lemma paint_old n colors y value v:ColorRange n colors->Vertex n y->Znth y colors 0<0->
 Vertex n v->Assigned colors v->Znth v(Paint colors y value)0=Znth v colors 0.
Proof. intros Hr Hy Hneg Hv Hseen;apply(paint_away n colors y value v Hr Hy Hv);unfold Assigned in Hseen;intros ->;lia. Qed.
Lemma paint_assigned n colors y value v:ColorRange n colors->Vertex n y->Vertex n v->0<=value->
 (Assigned(Paint colors y value)v<->v=y \/Assigned colors v).
Proof.
 intros Hr Hy Hv Hvalue;unfold Assigned;destruct(Z.eq_dec v y)as[->|Haway].
 - rewrite(paint_same n colors y value Hr Hy);tauto.
 - rewrite(paint_away n colors y value v Hr Hy Hv Haway);tauto.
Qed.
Lemma agrees_paint n bits colors y value:
 ColorRange n colors->Vertex n y->Agrees n bits colors->value=ColorCode(Znth y bits false)->Agrees n bits(Paint colors y value).
Proof.
 intros Hr Hy Ha Hvalue v Hv Hseen. unfold Assigned in Hseen.
 destruct(Z.eq_dec v y)as[->|Haway].
 - rewrite(paint_same n colors y value Hr Hy);assumption.
 - rewrite(paint_away n colors y value v Hr Hy Hv Haway)in Hseen|-*. apply Ha;assumption.
Qed.
Lemma flip_seen n bits colors v:Vertex n v->Assigned colors v->Znth v(FlipUnseen n bits colors)false=Znth v bits false.
Proof. intros Hv Hseen;unfold FlipUnseen;rewrite bits_at by assumption. unfold Assigned in Hseen. assert(Htest:Z.ltb(Znth v colors 0)0=false)by(apply Z.ltb_ge;assumption). rewrite Htest;reflexivity. Qed.
Lemma flip_unseen n bits colors v:Vertex n v->Znth v colors 0<0->Znth v(FlipUnseen n bits colors)false=negb(Znth v bits false).
Proof. intros Hv Hneg;unfold FlipUnseen;rewrite bits_at by assumption. assert(Htest:Z.ltb(Znth v colors 0)0=true)by(apply Z.ltb_lt;assumption). rewrite Htest;reflexivity. Qed.
Lemma flip_proper n edges bits colors:
 0<=n->(forall u v,Edge edges u v->Edge edges v u)->Closed n edges colors->Proper n edges bits->
 Proper n edges(FlipUnseen n bits colors).
Proof.
 intros Hn Hsym Hclosed[Hlen Hproper];split;[unfold FlipUnseen;apply bits_length;assumption|].
 intros u v He;destruct(Hproper u v He)as[Hu[Hv Hne]]. split;[assumption|];split;[assumption|].
 destruct(Z_le_dec 0(Znth u colors 0))as[Hseen|Hnot].
 - assert(Hvseen:Assigned colors v)by(apply(Hclosed u v Hu Hv He);assumption).
   rewrite(flip_seen n bits colors u Hu Hseen),(flip_seen n bits colors v Hv Hvseen);assumption.
 - assert(Hvnot:Znth v colors 0<0).
   { destruct(Z_le_dec 0(Znth v colors 0));[pose proof(Hclosed v u Hv Hu(Hsym u v He)ltac:(assumption));unfold Assigned in *;lia|lia]. }
   rewrite(flip_unseen n bits colors u Hu ltac:(lia)),(flip_unseen n bits colors v Hv Hvnot).
   destruct(Znth u bits false),(Znth v bits false);cbn;intuition congruence.
Qed.
Lemma root_extension n edges colors seed:
 0<=n->(forall u v,Edge edges u v->Edge edges v u)->ColorRange n colors->Closed n edges colors->Extendible n edges colors->
 Vertex n seed->Znth seed colors 0<0->Extendible n edges(Paint colors seed 0).
Proof.
 intros Hn Hsym Hr Hclosed Hext Hseed Hneg Hbip.
 destruct(Hext Hbip)as[bits[Hproper Hagree]]. destruct(Znth seed bits false)eqn:Hbit.
 - exists(FlipUnseen n bits colors);split;[apply flip_proper;assumption|].
   apply(agrees_paint n(FlipUnseen n bits colors)colors seed 0 Hr Hseed).
   + intros v Hv Hseen;rewrite(flip_seen n bits colors v Hv Hseen);apply Hagree;assumption.
   + rewrite(flip_unseen n bits colors seed Hseed Hneg),Hbit;reflexivity.
 - exists bits;split;[assumption|]. apply(agrees_paint n bits colors seed 0 Hr Hseed Hagree). rewrite Hbit;reflexivity.
Qed.
Lemma opposite_extension n edges colors x y:
 ColorRange n colors->Extendible n edges colors->Vertex n x->Vertex n y->Assigned colors x->Edge edges x y->
 Extendible n edges(Opposite colors x y).
Proof.
 intros Hr Hext Hx Hy Hseen He Hbip;destruct(Hext Hbip)as[bits[Hproper Hagree]].
 exists bits;split;[assumption|]. unfold Opposite;apply(agrees_paint n bits colors y(1-Znth x colors 0)Hr Hy Hagree).
 destruct Hproper as[Hlen Hedges]. destruct(Hedges x y He)as[Hu[Hv Hne]].
 rewrite(Hagree x Hx Hseen). symmetry;apply code_opposite;assumption.
Qed.
Lemma coloring_conflict n edges colors x y:
 Extendible n edges colors->Vertex n x->Vertex n y->Assigned colors x->Assigned colors y->
 Edge edges x y->Znth x colors 0=Znth y colors 0->~Bipartite n edges.
Proof.
 intros Hext Hx Hy Hseenx Hseeny He Heq Hbip;destruct(Hext Hbip)as[bits[Hproper Hagree]].
 destruct Hproper as[Hlen Hedges]. destruct(Hedges x y He)as[Hu[Hv Hne]]. apply Hne;apply code_injective.
 rewrite <-(Hagree x Hx Hseenx),<-(Hagree y Hy Hseeny);assumption.
Qed.
Lemma complete_initial n edges:0<=n->Complete n edges 1(Unseen n).
Proof.
 intros Hn. assert(Hrange:ColorRange n(Unseen n)).
 { split;[apply unseen_length;assumption|]. intros v Hv;rewrite unseen_at by exact Hv;lia. }
 unfold Complete;split;[assumption|]. split.
 - intros[bits Hb]. exists bits;split;[assumption|]. intros v Hv Hseen;unfold Assigned in Hseen;rewrite unseen_at in Hseen by exact Hv;lia.
 - split;[tauto|]. split.
   + intros u v Hu Hv He Hseen;unfold Assigned in Hseen;rewrite unseen_at in Hseen by exact Hu;lia.
   + intros Hok u v Hu Hv He Hseen;unfold Assigned in Hseen;rewrite unseen_at in Hseen by exact Hu;lia.
Qed.
Lemma outer_initial n edges:0<=n->Outer n edges 0 1(Unseen n).
Proof. intros Hn;split;[apply complete_initial;assumption|intros v Hv;lia]. Qed.
Lemma complete_proper n edges ok colors:0<=n->GraphWF n edges->Complete n edges ok colors->
 (forall v,Vertex n v->Assigned colors v)->ok=1->Proper n edges(BoolColors n colors).
Proof.
 intros Hn Hwf[Hr[Hext[Hflag[Hclosed Hchecked]]]]Hseen Hok.
 split;[unfold BoolColors;apply bits_length;assumption|]. intros u v He;destruct(Hwf u v He)as[Hu Hv].
 split;[assumption|];split;[assumption|].
 pose proof(Hchecked Hok u v Hu Hv He(Hseen u Hu))as Hne.
 unfold BoolColors;rewrite !bits_at by assumption.
 pose proof(proj2 Hr u Hu)as Hru;pose proof(proj2 Hr v Hv)as Hrv.
 pose proof(Hseen u Hu)as Hsu;pose proof(Hseen v Hv)as Hsv;unfold Assigned in Hsu,Hsv.
 intros Heq;apply Hne. rewrite <-(color_boolean(Znth u colors 0)ltac:(lia)),<-(color_boolean(Znth v colors 0)ltac:(lia));rewrite Heq;reflexivity.
Qed.
Lemma outer_answer n us vs colors matrix ok:
 0<=n->Inputs n us vs->OuterState n us vs n ok colors matrix->BipartiteAnswer n us vs colors ok.
Proof.
 intros Hn Hin[Hm[Hcomplete Hprefix]]. pose proof Hcomplete as[Hr[Hext[Hflag Hrest]]].
 destruct Hflag as[[Hok Hnot]|Hok].
 - right;split;[assumption|]. intros Hb;apply Hnot;apply bipartite_sym;assumption.
 - left;split;[assumption|]. apply proper_sym. apply(complete_proper n(UGraph us vs)ok colors Hn);try assumption.
   + apply sym_graph_wf;apply inputs_graph_wf;assumption.
Qed.

Lemma outer_skip n edges seed ok colors:Outer n edges seed ok colors->Assigned colors seed->Outer n edges(seed+1)ok colors.
Proof. intros[Hcomplete Hprefix]Hseed;split;[assumption|]. intros v Hv;destruct(Z.eq_dec v seed)as[->|Haway];[assumption|apply Hprefix;lia]. Qed.
Lemma component_initial n edges seed base_ok base:
 (forall u v,Edge edges u v->Edge edges v u)->Outer n edges seed base_ok base->Vertex n seed->Znth seed base 0<0->
 Component n edges seed base_ok base[seed](Paint base seed 0)base_ok.
Proof.
 intros Hsym Houter Hseed Hneg. pose proof Houter as[[Hrange[Hext[Hflag[Hclosed Hchecked]]]]Hprefix].
 assert(Hn:0<=n)by(unfold Vertex in Hseed;lia).
 constructor.
 - apply paint_range;try assumption;lia.
 - apply root_extension;assumption.
 - assumption.
 - assumption.
 - lia.
 - intros v Hv Hseen;apply(paint_old n base seed 0 v Hrange Hseed Hneg Hv Hseen).
 - intros v Hv;rewrite(paint_assigned n base seed 0 v Hrange Hseed Hv ltac:(lia));cbn[In];intuition congruence.
 - constructor;[tauto|constructor].
 - constructor;[assumption|constructor].
 - intros v Hin;destruct Hin as[<-|Hfalse];[unfold Assigned;lia|contradiction].
 - left;reflexivity.
Qed.
Lemma component_member_valid n edges seed base_ok base queue colors ok v:
 Component n edges seed base_ok base queue colors ok->In v queue->Vertex n v.
Proof. intros Hc Hin;pose proof(comp_valid Hc)as Hv;rewrite Forall_forall in Hv;apply Hv;assumption. Qed.
Lemma component_member_seen n edges seed base_ok base queue colors ok v:
 Component n edges seed base_ok base queue colors ok->In v queue->Assigned colors v.
Proof.
 intros Hc Hin;pose proof(component_member_valid n edges seed base_ok base queue colors ok v Hc Hin)as Hv.
 apply(comp_seen Hc v Hv);tauto.
Qed.
Lemma component_unseen n edges seed base_ok base queue colors ok y:
 Component n edges seed base_ok base queue colors ok->Vertex n y->Znth y colors 0<0->~In y queue /\~Assigned base y.
Proof.
 intros Hc Hy Hneg;split.
 - intros Hin;pose proof(component_member_seen n edges seed base_ok base queue colors ok y Hc Hin);unfold Assigned in *;lia.
 - intros Hseen;assert(Assigned colors y)by(apply(comp_seen Hc y Hy);tauto);unfold Assigned in *;lia.
Qed.
Lemma component_discover n edges seed base_ok base queue colors ok x y:
 Component n edges seed base_ok base queue colors ok->In x queue->Vertex n y->Znth y colors 0<0->Edge edges x y->
 Component n edges seed base_ok base(queue++[y])(Opposite colors x y)ok.
Proof.
 intros Hc Hxin Hy Hneg He. pose proof(comp_range Hc)as Hr.
 pose proof(component_member_valid n edges seed base_ok base queue colors ok x Hc Hxin)as Hx.
 pose proof(component_member_seen n edges seed base_ok base queue colors ok x Hc Hxin)as Hseenx.
 pose proof(component_unseen n edges seed base_ok base queue colors ok y Hc Hy Hneg)as[Hnot Hfresh].
 pose proof(proj2 Hr x Hx)as Hxrange. unfold Assigned in Hseenx.
 assert(Hnew:0<=1-Znth x colors 0<=1)by lia.
 constructor.
 - unfold Opposite;apply paint_range;assumption.
 - apply opposite_extension with(n:=n)(edges:=edges);try assumption;apply(comp_extend Hc).
 - apply(comp_flag Hc).
 - apply(comp_base Hc).
 - apply(comp_ok Hc).
 - intros v Hv Hseenbase.
   assert(Hseen:Assigned colors v)by(apply(comp_seen Hc v Hv);tauto).
   unfold Opposite;rewrite(paint_old n colors y(1-Znth x colors 0)v Hr Hy Hneg Hv Hseen);apply(comp_old Hc v Hv Hseenbase).
 - intros v Hv;unfold Opposite.
   rewrite(paint_assigned n colors y(1-Znth x colors 0)v Hr Hy Hv ltac:(lia)),(comp_seen Hc v Hv),in_app_iff.
   cbn[In];intuition congruence.
 - apply NoDup_app;[apply(comp_nodup Hc)|constructor;[tauto|constructor]|].
   intros v Hv Hin;destruct Hin as[Heq|Hfalse];[subst v;contradiction|contradiction].
 - apply Forall_app;split;[apply(comp_valid Hc)|constructor;[assumption|constructor]].
 - intros v Hin;rewrite in_app_iff in Hin;destruct Hin as[Hin|[<-|Hfalse]];[apply(comp_fresh Hc v Hin)|assumption|contradiction].
 - apply in_or_app;left;apply(comp_seed Hc).
Qed.
Lemma component_zero n edges seed base_ok base queue colors ok:
 Component n edges seed base_ok base queue colors ok->~Bipartite n edges->
 Component n edges seed base_ok base queue colors 0.
Proof.
 intros Hc Hnot. pose proof(comp_base Hc)as[[Hr[He[Hflag Hrest]]]Hprefix].
 constructor;try apply(comp_range Hc);try apply(comp_extend Hc);try apply(comp_base Hc);
 try apply(comp_old Hc);try apply(comp_seen Hc);try apply(comp_nodup Hc);try apply(comp_valid Hc);
 try apply(comp_fresh Hc);try apply(comp_seed Hc).
 - tauto.
 - destruct Hflag as[[Hok Hno]|Hok];lia.
Qed.
Lemma component_queue_room n edges seed base_ok base queue colors ok y:
 0<=n->Component n edges seed base_ok base queue colors ok->Vertex n y->Znth y colors 0<0->Zlength queue<n.
Proof.
 intros Hn Hc Hy Hneg. apply(bounded_queue_room n queue y Hn(comp_nodup Hc)(comp_valid Hc)Hy).
 exact(proj1(component_unseen n edges seed base_ok base queue colors ok y Hc Hy Hneg)).
Qed.
Lemma component_finish n edges seed base_ok base queue colors ok head:
 Component n edges seed base_ok base queue colors ok->head=Zlength queue->Processed n edges head ok queue colors->
 Outer n edges(seed+1)ok colors.
Proof.
 intros Hc Hend Hp. pose proof(comp_base Hc)as[Hbasecomplete Hprefix].
 pose proof Hbasecomplete as[Hbaserange[Hbaseext[Hbaseflag[Hbaseclosed Hbasechecked]]]].
 assert(Hbase_seen:forall v,Vertex n v->Assigned base v->Assigned colors v).
 { intros v Hv Hseen;apply(comp_seen Hc v Hv);tauto. }
 assert(Hdone:forall u v,Vertex n u->Vertex n v->Edge edges u v->In u queue->Checked ok colors u v).
 { intros u v Hu Hv He Hin. destruct(queue_index queue u Hin)as[i[Hi Hnth]].
   specialize(Hp i ltac:(lia)v Hv). rewrite Hnth in Hp;apply Hp;assumption. }
 split.
 - unfold Complete. split;[apply(comp_range Hc)|]. split;[apply(comp_extend Hc)|].
   split;[apply(comp_flag Hc)|]. split.
   + intros u v Hu Hv He Hseen;apply(comp_seen Hc u Hu)in Hseen;destruct Hseen as[Hbase|Hin].
     * apply Hbase_seen;[assumption|apply(Hbaseclosed u v Hu Hv He Hbase)].
     * exact(proj1(Hdone u v Hu Hv He Hin)).
   + intros Hok u v Hu Hv He Hseen;apply(comp_seen Hc u Hu)in Hseen;destruct Hseen as[Hbase|Hin].
     * assert(Holdok:base_ok=1)by(pose proof(comp_ok Hc);destruct Hbaseflag as[[H0 Hno]|H1];lia).
       assert(Hvbase:Assigned base v)by(apply(Hbaseclosed u v Hu Hv He Hbase)).
       rewrite(comp_old Hc u Hu Hbase),(comp_old Hc v Hv Hvbase);apply(Hbasechecked Holdok u v Hu Hv He Hbase).
     * apply(proj2(Hdone u v Hu Hv He Hin)Hok).
 - intros v Hv;destruct(Z.eq_dec v seed)as[->|Haway].
   + apply(component_member_seen n edges seed base_ok base queue colors ok seed Hc(comp_seed Hc)).
   + assert(Hvbase:Assigned base v)by(apply Hprefix;lia).
     assert(Hvalid:Vertex n v).
     { pose proof(component_member_valid n edges seed base_ok base queue colors ok seed Hc(comp_seed Hc))as Hseed;unfold Vertex in *;lia. }
     apply Hbase_seen;assumption.
Qed.

Lemma checked_paint n colors y value ok u v:
 ColorRange n colors->Vertex n y->Znth y colors 0<0->Vertex n u->Vertex n v->Assigned colors u->
 Checked ok colors u v->Checked ok(Paint colors y value)u v.
Proof.
 intros Hr Hy Hneg Hu Hv Hseenu[Hseenv Hne]. unfold Checked,Assigned.
 rewrite(paint_old n colors y value u Hr Hy Hneg Hu Hseenu),(paint_old n colors y value v Hr Hy Hneg Hv Hseenv);tauto.
Qed.
Lemma checked_zero ok colors u v:Checked ok colors u v->Checked 0 colors u v.
Proof. intros[Hseen Hne];split;[assumption|intros;discriminate]. Qed.
Lemma row_pop n us vs seed base_ok base head ok queue colors matrix:
 LoopState n us vs seed base_ok base head ok queue colors matrix->head<Zlength queue->
 RowState n us vs seed base_ok base(head+1)(Znth head queue 0)0 ok queue colors matrix.
Proof.
 intros[Hm[Hc[Hhead Hp]]]Hrun. unfold RowState.
 split;[assumption|];split;[assumption|];split;[lia|];split.
 - replace(head+1-1)with head by lia;reflexivity.
 - split;[replace(head+1-1)with head by lia;assumption|]. intros v Hv Hlt;unfold Vertex in Hv;lia.
Qed.
Lemma row_values n us vs seed base_ok base head x upto ok queue colors matrix:
 RowState n us vs seed base_ok base head x upto ok queue colors matrix->
 Vertex n x /\0<=Znth x colors 0<=1 /\forall v,Vertex n v->-1<=Znth v colors 0<=1.
Proof.
 intros[Hm[Hc[Hhead[Hx Hrest]]]]. assert(Hin:In x queue)by(rewrite Hx;apply queue_nth_member;lia).
 pose proof(component_member_valid n(UGraph us vs)seed base_ok base queue colors ok x Hc Hin)as Hv.
 pose proof(component_member_seen n(UGraph us vs)seed base_ok base queue colors ok x Hc Hin)as Hseen.
 pose proof(comp_range Hc)as[Hlen Hr]. split;[assumption|];split;[pose proof(Hr x Hv);unfold Assigned in Hseen;lia|assumption].
Qed.
Lemma row_queue_room n us vs seed base_ok base head x upto ok queue colors matrix y:
 0<=n->RowState n us vs seed base_ok base head x upto ok queue colors matrix->Vertex n y->Znth y colors 0<0->Zlength queue<n.
Proof.
 intros Hn[Hm[Hc Hrest]]Hy Hneg;apply(component_queue_room n(UGraph us vs)seed base_ok base queue colors ok y Hn Hc Hy Hneg).
Qed.
Lemma row_skip n us vs seed base_ok base head x upto ok queue colors matrix:
 RowState n us vs seed base_ok base head x upto ok queue colors matrix->~Edge(UGraph us vs)x upto->
 RowState n us vs seed base_ok base head x(upto+1)ok queue colors matrix.
Proof.
 intros[Hm[Hc[Hhead[Hx[Hp Hr]]]]]Hno;unfold RowState.
 split;[assumption|];split;[assumption|];split;[assumption|];split;[assumption|];split;[assumption|].
 intros v Hv Hlt He;destruct(Z.eq_dec v upto)as[->|Haway];[contradiction|apply Hr;try assumption;lia].
Qed.
Lemma row_different n us vs seed base_ok base head x upto ok queue colors matrix:
 RowState n us vs seed base_ok base head x upto ok queue colors matrix->Assigned colors upto->
 Znth x colors 0<>Znth upto colors 0->RowState n us vs seed base_ok base head x(upto+1)ok queue colors matrix.
Proof.
 intros[Hm[Hc[Hhead[Hx[Hp Hr]]]]]Hseen Hne;unfold RowState.
 split;[assumption|];split;[assumption|];split;[assumption|];split;[assumption|];split;[assumption|].
 intros v Hv Hlt He;destruct(Z.eq_dec v upto)as[->|Haway];[unfold Checked;tauto|apply Hr;try assumption;lia].
Qed.
Lemma row_discover n us vs seed base_ok base head x upto ok queue colors matrix:
 RowState n us vs seed base_ok base head x upto ok queue colors matrix->Vertex n upto->Znth upto colors 0<0->Edge(UGraph us vs)x upto->
 RowState n us vs seed base_ok base head x(upto+1)ok(queue++[upto])(Opposite colors x upto)matrix.
Proof.
 intros Hrow Hy Hneg He. pose proof Hrow as[Hm[Hc[Hhead[Hx[Hp Hr]]]]].
 assert(Hi:0<=head-1<Zlength queue)by lia.
 assert(Hin:In x queue)by(rewrite Hx;apply queue_nth_member;assumption).
 pose proof(row_values n us vs seed base_ok base head x upto ok queue colors matrix Hrow)as[Hv[Hxrange Hall]].
 pose proof(comp_range Hc)as Hrange.
 assert(Hseenu:Assigned colors x)by(unfold Assigned;lia).
 unfold RowState;split;[assumption|];split.
 - apply(component_discover n(UGraph us vs)seed base_ok base queue colors ok x upto Hc Hin Hy Hneg He).
 - split;[rewrite Zlength_app,Zlength_cons,Zlength_nil;lia|];split.
   + rewrite znth_append_before by assumption;assumption.
   + split.
     * intros i Hih v Hvv Hev. rewrite znth_append_before in Hev|-* by lia.
       pose proof(Hp i Hih v Hvv Hev)as Hchecked.
       assert(Hiv:Vertex n(Znth i queue 0))by(apply nth_vertex with(xs:=queue);[apply(comp_valid Hc)|lia]).
       assert(Hiseen:Assigned colors(Znth i queue 0))by(apply(component_member_seen n(UGraph us vs)seed base_ok base queue colors ok _ Hc);apply queue_nth_member;lia).
       unfold Opposite;apply(checked_paint n colors upto(1-Znth x colors 0)ok _ v Hrange Hy Hneg Hiv Hvv Hiseen Hchecked).
     * intros v Hvv Hlt Hev;destruct(Z.eq_dec v upto)as[->|Haway].
       -- unfold Checked,Assigned,Opposite.
          rewrite(paint_same n colors upto(1-Znth x colors 0)Hrange Hy),(paint_old n colors upto(1-Znth x colors 0)x Hrange Hy Hneg Hv Hseenu).
          split;[lia|intros;lia].
       -- pose proof(Hr v Hvv ltac:(lia)Hev)as Hchecked.
          unfold Opposite;apply(checked_paint n colors upto(1-Znth x colors 0)ok x v Hrange Hy Hneg Hv Hvv Hseenu Hchecked).
Qed.
Lemma row_conflict n us vs seed base_ok base head x upto ok queue colors matrix:
 RowState n us vs seed base_ok base head x upto ok queue colors matrix->Vertex n upto->Assigned colors upto->Edge(UGraph us vs)x upto->
 Znth x colors 0=Znth upto colors 0->RowState n us vs seed base_ok base head x(upto+1)0 queue colors matrix.
Proof.
 intros Hrow Hy Hseeny He Heq. pose proof Hrow as[Hm[Hc[Hhead[Hx[Hp Hr]]]]].
 pose proof(row_values n us vs seed base_ok base head x upto ok queue colors matrix Hrow)as[Hv[Hval Hrest]].
 assert(Hseenu:Assigned colors x)by(unfold Assigned;lia).
 pose proof(coloring_conflict n(UGraph us vs)colors x upto(comp_extend Hc)Hv Hy Hseenu Hseeny He Heq)as Hnot.
 unfold RowState;split;[assumption|];split;[apply(component_zero n(UGraph us vs)seed base_ok base queue colors ok Hc Hnot)|].
 split;[assumption|];split;[assumption|];split.
 - intros i Hi v Hvv Hev;apply checked_zero with(ok:=ok);apply Hp;assumption.
 - intros v Hvv Hlt Hev;destruct(Z.eq_dec v upto)as[->|Haway].
   + split;[assumption|intros;discriminate].
   + apply checked_zero with(ok:=ok);apply Hr;try assumption;lia.
Qed.
Lemma row_finish n us vs seed base_ok base head x ok queue colors matrix:
 RowState n us vs seed base_ok base head x n ok queue colors matrix->LoopState n us vs seed base_ok base head ok queue colors matrix.
Proof.
 intros[Hm[Hc[Hhead[Hx[Hp Hr]]]]];unfold LoopState.
 split;[assumption|];split;[assumption|];split;[lia|]. intros i Hi v Hv He.
 destruct(Z.eq_dec i(head-1))as[->|Haway].
 - rewrite <-Hx in He|-*;apply Hr;try assumption;unfold Vertex in Hv;lia.
 - apply Hp;try assumption;lia.
Qed.
Lemma loop_finish n us vs seed base_ok base head ok queue colors matrix:
 LoopState n us vs seed base_ok base head ok queue colors matrix->head=Zlength queue->
 OuterState n us vs(seed+1)ok colors matrix.
Proof.
 intros[Hm[Hc[Hhead Hp]]]Hend;split;[assumption|]. apply(component_finish n(UGraph us vs)seed base_ok base queue colors ok head Hc Hend Hp).
Qed.

Lemma sym_snoc edges a b:SymEdges(edges++[(a,b)])=(SymEdges edges++[(a,b)])++[(b,a)].
Proof. unfold SymEdges;rewrite flat_map_app;cbn[flat_map fst snd app];rewrite <-app_assoc;reflexivity. Qed.
Lemma matrix_built_initial n us vs:0<=n->MatrixBuilt n us vs 0(Zeros(n*n)).
Proof.
 intros Hn;unfold MatrixBuilt,UPrefix,SymEdges,EdgePrefix,GraphEdges,sublist;cbn[firstn skipn combine flat_map].
 split;[apply zeros_length;nia|]. intros x y Hx Hy;rewrite zeros_at;reflexivity.
Qed.
Lemma matrix_built_step n us vs count matrix:
 Inputs n us vs->0<=count<Zlength us->MatrixBuilt n us vs count matrix->
 MatrixBuilt n us vs(count+1)
 (replace_Znth(Znth count vs 0*n+Znth count us 0)1(replace_Znth(Znth count us 0*n+Znth count vs 0)1 matrix)).
Proof.
 intros Hin Hi Hmat;pose proof(input_edge_bounds n us vs count Hin Hi)as[Hu Hv]. unfold MatrixBuilt,UPrefix in *.
 rewrite edge_prefix_snoc by(destruct Hin as[Hlen _];assumption). rewrite sym_snoc.
 apply matrix_add_edge;try assumption. apply matrix_add_edge;assumption.
Qed.
Lemma matrix_complete n us vs count matrix:Inputs n us vs->count=Zlength us->MatrixBuilt n us vs count matrix->Matrix n(UGraph us vs)matrix.
Proof.
 intros[Hlen Hrest]Hcount Hm;unfold MatrixBuilt,UPrefix in Hm;rewrite edge_prefix_complete in Hm by assumption;exact Hm.
Qed.
Lemma loop_initial n us vs seed base_ok base matrix:
 Matrix n(UGraph us vs)matrix->Outer n(UGraph us vs)seed base_ok base->Vertex n seed->Znth seed base 0<0->
 LoopState n us vs seed base_ok base 0 base_ok[seed](Paint base seed 0)matrix.
Proof.
 intros Hm Ho Hv Hneg;split;[assumption|];split.
 - apply component_initial;try assumption;intros u v;apply sym_edge_symmetric.
 - split;[rewrite Zlength_cons,Zlength_nil;lia|]. intros i Hi;lia.
Qed.

From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.
Local Opaque IntArray.full IntArray.undef_seg IntArray.undef_full.
Lemma forget_queue address written capacity queue:0<=written<=capacity->
 IntArray.full address written queue **IntArray.undef_seg address written capacity|--IntArray.undef_full address capacity.
Proof.
 intros Hbounds;sep_apply(IntArray.full_to_undef_full address written queue).
 sep_apply(IntArray.undef_full_to_undef_seg address written).
 sep_apply(IntArray.undef_seg_merge_to_undef_full address 0 written capacity Hbounds).
 replace(address+0*sizeof(INT))with address by lia;replace(capacity-0)with capacity by lia;entailer!.
Qed.
