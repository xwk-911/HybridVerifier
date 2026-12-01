(* Case-local list and matrix support. The elementary rectangular index/list
   arguments follow the max_matching construction; there are no cross-case imports. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import
  spec_lib flow_lemmas cut_lemmas bounds_lemmas operational.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma zeros_length n:0<=n->Zlength(Zeros n)=n.
Proof. intros H;unfold Zeros;rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma zeros_at n i:Znth i(Zeros n)0=0.
Proof. unfold Zeros,Znth;apply nth_repeat. Qed.
Lemma unseen_length n:0<=n->Zlength(Unseen n)=n.
Proof. intros H;unfold Unseen;rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma unseen_step i:0<=i->Unseen i++[-1]=Unseen(i+1).
Proof. intros H;unfold Unseen;replace(Z.to_nat(i+1))with(Z.to_nat i+1)%nat by lia;rewrite repeat_app;reflexivity. Qed.
Lemma replace_length {A}(xs:list A)i value:Zlength(replace_Znth i value xs)=Zlength xs.
Proof.
 unfold replace_Znth;rewrite !Zlength_correct;f_equal.
 generalize(Z.to_nat i);induction xs as[|x xs IH];intros k;destruct k;cbn[replace_nth length];try reflexivity;f_equal;apply IH.
Qed.
Lemma forall_nth {A}(P:A->Prop)xs i(default:A):Forall P xs->0<=i<Zlength xs->P(Znth i xs default).
Proof. intros H Hi;apply(proj1(Forall_forall _ _)H);unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia. Qed.
Lemma forall_replace {A}(P:A->Prop)xs i value:Forall P xs->P value->Forall P(replace_Znth i value xs).
Proof.
 unfold replace_Znth;generalize(Z.to_nat i);induction xs as[|x xs IH];intros k Hfor Hvalue;destruct k;cbn[replace_nth];try constructor.
 - exact Hvalue.
 - inversion Hfor;assumption.
 - inversion Hfor;assumption.
 - inversion Hfor;subst;apply IH;assumption.
Qed.
Lemma input_edge_bounds n s t us vs cs i:Inputs n s t us vs cs->0<=i<Zlength us->
 Vertex n(Znth i us 0)/\Vertex n(Znth i vs 0)/\0<=Znth i cs 0<=100000.
Proof.
 intros[Hn[Hs[Ht[Hne[Huv[Huc[Hu[Hv[Hc Hnd]]]]]]]]]Hi.
 assert(Hvs:Zlength vs=Zlength us)by(rewrite !Zlength_correct;lia).
 assert(Hcs:Zlength cs=Zlength us)by(rewrite !Zlength_correct;lia).
 split;[eapply forall_nth;[exact Hu|exact Hi]|split;[eapply forall_nth;[exact Hv|lia]|eapply forall_nth;[exact Hc|lia]]].
Qed.
Lemma matrix_index n x y:Vertex n x->Vertex n y->0<=x*n+y<n*n.
Proof. unfold Vertex;intros;nia. Qed.
Lemma matrix_index_injective n x y a b:Vertex n x->Vertex n y->Vertex n a->Vertex n b->
 (x*n+y=a*n+b<->x=a/\y=b).
Proof.
 unfold Vertex;intros Hx Hy Ha Hb;split;[intro Heq|intros[-> ->];reflexivity].
 assert(Hxa:x=a)by(destruct(Z.lt_trichotomy x a)as[Hlt|[He|Hgt]];[nia|assumption|nia]);subst x;split;[reflexivity|lia].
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
Lemma prefix_complete(xs:list Z):sublist 0(Zlength xs)xs=xs.
Proof. unfold sublist;cbn[skipn];rewrite Zlength_correct,Nat2Z.id,firstn_all;reflexivity. Qed.
Lemma firstn_combine_same {A B}(xs:list A)(ys:list B)k:
 combine(firstn k xs)(firstn k ys)=firstn k(combine xs ys).
Proof. revert xs ys;induction k;intros xs ys;destruct xs;destruct ys;cbn[firstn combine];auto;f_equal;apply IHk. Qed.
Lemma nth_combine_same {A B}(xs:list A)(ys:list B)(a:A)(b:B)k:
 (k<length xs)%nat->(k<length ys)%nat->nth k(combine xs ys)(a,b)=(nth k xs a,nth k ys b).
Proof. revert xs ys;induction k;intros xs ys Hx Hy;destruct xs;destruct ys;cbn[length]in *;try lia;cbn[combine nth];auto;apply IHk;lia. Qed.
Lemma nth_fresh_prefix {A}(xs:list A)(default:A)k:
 NoDup xs->(k<length xs)%nat->~In(nth k xs default)(firstn k xs).
Proof.
 revert xs;induction k as[|k IH];intros xs Hnd Hk;[cbn[firstn];tauto|].
 destruct xs as[|x xs];[cbn[length]in Hk;lia|].
 inversion Hnd as[|? ? Hfresh Htail];subst;cbn[firstn nth].
 intros[Heq|Hin].
 - apply Hfresh;rewrite Heq;apply nth_In;cbn[length]in Hk;lia.
 - apply(IH xs Htail ltac:(cbn[length]in Hk;lia));exact Hin.
Qed.
Lemma input_prefix_fresh n s t us vs cs i:Inputs n s t us vs cs->0<=i<Zlength us->
 ~In(Znth i us 0,Znth i vs 0)(combine(sublist 0 i us)(sublist 0 i vs)).
Proof.
 intros[Hn[Hs[Ht[Hne[Huv[Huc[Hu[Hv[Hc Hnd]]]]]]]]]Hi.
 unfold sublist,Znth;cbn[skipn Z.to_nat];rewrite firstn_combine_same.
 rewrite <-nth_combine_same by(rewrite Zlength_correct in Hi;lia).
 apply nth_fresh_prefix;[exact Hnd|rewrite length_combine,Huv,Nat.min_id;rewrite Zlength_correct in Hi;lia].
Qed.
Lemma capacity_cons us vs cs u v c x y:
 Capacity(u::us)(v::vs)(c::cs)x y=(if(Z.eqb x u&&Z.eqb y v)%bool then c else 0)+Capacity us vs cs x y.
Proof. unfold Capacity;cbn[combine fold_right];destruct(Z.eqb x u&&Z.eqb y v)%bool;lia. Qed.
Lemma capacity_snoc us vs cs u v c x y:length us=length vs->length us=length cs->
 Capacity(us++[u])(vs++[v])(cs++[c])x y=
 Capacity us vs cs x y+(if(Z.eqb x u&&Z.eqb y v)%bool then c else 0).
Proof.
 revert vs cs;induction us as[|a us IH];intros vs cs Huv Huc;destruct vs as[|b vs];destruct cs as[|d cs];cbn[length]in *;try discriminate.
 - cbn[app];rewrite capacity_cons;unfold Capacity;cbn[combine fold_right];lia.
 - cbn[app];rewrite !capacity_cons,IH by lia;lia.
Qed.
Lemma prefix_lengths(us vs:list Z)i:length us=length vs->length(sublist 0 i us)=length(sublist 0 i vs).
Proof. intro H;unfold sublist;cbn[skipn Z.to_nat];rewrite !length_firstn,H;reflexivity. Qed.
Lemma build_initial n us vs cs:0<=n->BuildState n us vs cs 0(Zeros(n*n)).
Proof.
 intro Hn;split;[apply zeros_length;nia|split].
 - unfold Zeros;induction(Z.to_nat(n*n));constructor;auto;lia.
 - intros x y Hx Hy;unfold MatrixOf;rewrite zeros_at;unfold sublist,Capacity;reflexivity.
Qed.
Lemma build_step n s t us vs cs i values:
 Inputs n s t us vs cs->0<=i<Zlength us->BuildState n us vs cs i values->
 BuildState n us vs cs(i+1)(replace_Znth(Znth i us 0*n+Znth i vs 0)
   (Znth(Znth i us 0*n+Znth i vs 0)values 0+Znth i cs 0)values).
Proof.
 intros Hinput Hi[Hlen[Hbounds Hlookup]].
 pose proof Hinput as[Hn[Hs[Ht[Hne[Huv[Huc[Hu[Hv[Hc Hnd]]]]]]]]].
 destruct(input_edge_bounds _ _ _ _ _ _ _ Hinput Hi)as[Ha[Hb Hcapacity]].
 pose proof(input_prefix_fresh _ _ _ _ _ _ _ Hinput Hi)as Hfresh.
 assert(Hold:Znth(Znth i us 0*n+Znth i vs 0)values 0=0).
 { change(MatrixOf n values(Znth i us 0)(Znth i vs 0)=0);rewrite Hlookup by assumption;apply capacity_absent;exact Hfresh. }
 rewrite Hold;split;[rewrite replace_length;exact Hlen|split].
 - apply forall_replace;[exact Hbounds|lia].
 - intros x y Hx Hy;unfold MatrixOf.
   rewrite !prefix_snoc by(rewrite !Zlength_correct in *;lia).
   rewrite capacity_snoc by(apply prefix_lengths;assumption).
   assert(Hidx:0<=Znth i us 0*n+Znth i vs 0<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
   assert(Hxy:0<=x*n+y<Zlength values)by(rewrite Hlen;apply matrix_index;assumption).
   destruct(Z.eq_dec x(Znth i us 0))as[Hxmatch|Hxother];destruct(Z.eq_dec y(Znth i vs 0))as[Hymatch|Hyother].
   + subst x y;rewrite Znth_replace_Znth_Same by exact Hidx;rewrite !Z.eqb_refl;cbn[andb];rewrite <-Hlookup by assumption;unfold MatrixOf;rewrite Hold;lia.
   + assert(Hdifferent:Znth i us 0*n+Znth i vs 0<>x*n+y).
     { intro Heq;assert(Heq':x*n+y=Znth i us 0*n+Znth i vs 0)by lia;apply(matrix_index_injective n x y(Znth i us 0)(Znth i vs 0)Hx Hy Ha Hb)in Heq';tauto. }
     rewrite Znth_replace_Znth_Diff by assumption.
     assert(Hfalse:(Z.eqb x(Znth i us 0)&&Z.eqb y(Znth i vs 0))%bool=false)by(apply andb_false_iff;right;apply Z.eqb_neq;exact Hyother).
     rewrite Hfalse;rewrite <-Hlookup by assumption;unfold MatrixOf;lia.
   + assert(Hdifferent:Znth i us 0*n+Znth i vs 0<>x*n+y).
     { intro Heq;assert(Heq':x*n+y=Znth i us 0*n+Znth i vs 0)by lia;apply(matrix_index_injective n x y(Znth i us 0)(Znth i vs 0)Hx Hy Ha Hb)in Heq';tauto. }
     rewrite Znth_replace_Znth_Diff by assumption.
     assert(Hfalse:(Z.eqb x(Znth i us 0)&&Z.eqb y(Znth i vs 0))%bool=false)by(apply andb_false_iff;left;apply Z.eqb_neq;exact Hxother).
     rewrite Hfalse;rewrite <-Hlookup by assumption;unfold MatrixOf;lia.
   + assert(Hdifferent:Znth i us 0*n+Znth i vs 0<>x*n+y).
     { intro Heq;assert(Heq':x*n+y=Znth i us 0*n+Znth i vs 0)by lia;apply(matrix_index_injective n x y(Znth i us 0)(Znth i vs 0)Hx Hy Ha Hb)in Heq';tauto. }
     rewrite Znth_replace_Znth_Diff by assumption.
     assert(Hfalse:(Z.eqb x(Znth i us 0)&&Z.eqb y(Znth i vs 0))%bool=false)by(apply andb_false_iff;left;apply Z.eqb_neq;exact Hxother).
     rewrite Hfalse;rewrite <-Hlookup by assumption;unfold MatrixOf;lia.
Qed.
Lemma outer_initial n s t us vs cs values:
 Inputs n s t us vs cs->BuildState n us vs cs(Zlength us)values->OuterState n s t us vs cs values 0.
Proof.
 intros Hinput[Hlen[Hbounds Hlookup]];pose proof Hinput as[Hn[Hs[Ht[Hne[Huv[Huc Hrest]]]]]].
 assert(Hvs:Zlength vs=Zlength us)by(rewrite !Zlength_correct;lia).
 assert(Hcs:Zlength cs=Zlength us)by(rewrite !Zlength_correct;lia).
 assert(Hvsfull:sublist 0(Zlength us)vs=vs)by(rewrite <-Hvs;apply prefix_complete).
 assert(Hcsfull:sublist 0(Zlength us)cs=cs)by(rewrite <-Hcs;apply prefix_complete).
 rewrite(prefix_complete us),Hvsfull,Hcsfull in Hlookup.
 split;[split;[exact Hlen|apply Forall_forall;intros c Hc;pose proof((proj1(Forall_forall _ _)Hbounds)c Hc)as Hbound;cbv beta in Hbound;lia]|].
 split;[lia|exists ZeroNet;split].
 - apply zero_net_feasible;intros x y Hx Hy;exact(proj1(inputs_capacity _ _ _ _ _ _ Hinput x y)).
 - split;[split;[exact Hlen|intros x y Hx Hy;unfold Residual,ZeroNet;rewrite Hlookup by assumption;lia]|].
   apply zsum_zero.
Qed.

Print Assumptions zeros_length.
Print Assumptions zeros_at.
Print Assumptions unseen_length.
Print Assumptions unseen_step.
Print Assumptions replace_length.
Print Assumptions forall_nth.
Print Assumptions forall_replace.
Print Assumptions input_edge_bounds.
Print Assumptions matrix_index.
Print Assumptions matrix_index_injective.
Print Assumptions firstn_snoc.
Print Assumptions prefix_snoc.
Print Assumptions prefix_complete.
Print Assumptions firstn_combine_same.
Print Assumptions nth_combine_same.
Print Assumptions nth_fresh_prefix.
Print Assumptions input_prefix_fresh.
Print Assumptions capacity_cons.
Print Assumptions capacity_snoc.
Print Assumptions prefix_lengths.
Print Assumptions build_initial.
Print Assumptions build_step.
Print Assumptions outer_initial.
