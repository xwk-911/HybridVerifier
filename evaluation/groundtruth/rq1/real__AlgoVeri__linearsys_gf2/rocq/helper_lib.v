Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Lists.List Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From PVbenchAlgoVeri.AlgoVeri.linearsys_gf2.rocq Require Import spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma boolz_binary value:BinaryValue(BoolZ value).
Proof. destruct value;unfold BoolZ,BinaryValue;auto. Qed.
Lemma boolz_asbool value:AsBool(BoolZ value)=value.
Proof. destruct value;reflexivity. Qed.
Lemma binary_asbool value:BinaryValue value->BoolZ(AsBool value)=value.
Proof. intros [-> | ->];reflexivity. Qed.
Lemma boolz_xor a b:BoolZ(xorb a b)=AddGF2(BoolZ a)(BoolZ b).
Proof. destruct a,b;reflexivity. Qed.
Lemma boolz_and a b:BoolZ(andb a b)=MulGF2(BoolZ a)(BoolZ b).
Proof. destruct a,b;reflexivity. Qed.
Lemma binary_xor a b:BinaryValue a->BinaryValue b->
 Z.lxor a b=BoolZ(xorb(AsBool a)(AsBool b)).
Proof. intros [-> | ->] [-> | ->];reflexivity. Qed.
Lemma binary_land_one value:BinaryValue value->Z.land value 1=value.
Proof. intros [-> | ->];reflexivity. Qed.
Lemma xor_cancel a b:xorb(xorb a b)b=a.
Proof. destruct a,b;reflexivity. Qed.
Lemma xor_right_cancel a b c:xorb a c=xorb b c->a=b.
Proof. destruct a,b,c;cbn;intros;congruence. Qed.
Lemma dot_ext row other x count:
 (forall index,0<=index<Z.of_nat count->row index=other index)->DotN row x count=DotN other x count.
Proof.
 intros Heq;induction count as[|count IH];[reflexivity|].
 cbn[DotN];rewrite IH by(intros index Hi;apply Heq;lia).
 rewrite Heq by lia;reflexivity.
Qed.

Lemma vertices_length count:0<=count->Zlength(Vertices count)=count.
Proof.
 intros Hcount;unfold Vertices;rewrite Zlength_correct,length_map,length_seq.
 rewrite Z2Nat.id by assumption;reflexivity.
Qed.
Lemma vertices_in count index:0<=count->(In index(Vertices count)<->Index count index).
Proof.
 intros Hcount;unfold Vertices,Index;rewrite in_map_iff;split.
 - intros[k[<- Hk]];apply in_seq in Hk;lia.
 - intros Hi;exists(Z.to_nat index);split;[apply Z2Nat.id;lia|].
   apply in_seq;lia.
Qed.
Lemma row_length cols matrix row:0<=cols->Zlength(Row cols matrix row)=cols.
Proof.
 intros Hcols;unfold Row;rewrite Zlength_correct,length_map,<-Zlength_correct.
 apply vertices_length;assumption.
Qed.
Lemma row_at cols matrix row col:Index cols col->
 Znth col(Row cols matrix row)0=Znth(row*cols+col)matrix 0.
Proof.
 intros Hcol;unfold Index in Hcol;unfold Row,Vertices,Znth;rewrite map_map.
 rewrite(map_nth_len nat Z(fun i=>nth(Z.to_nat(row*cols+Z.of_nat i))matrix 0)
   (seq 0(Z.to_nat cols))(Z.to_nat col)0 0%nat)by(rewrite length_seq;lia).
 rewrite seq_nth by lia;cbn[Nat.add];rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma binary_at values index:Binary values->0<=index<Zlength values->BinaryValue(Znth index values 0).
Proof.
 intros Hvalues Hi;unfold Binary in Hvalues;rewrite Forall_forall in Hvalues;apply Hvalues.
 unfold Znth;apply nth_In;rewrite Zlength_correct in Hi;lia.
Qed.
Lemma row_binary rows cols matrix row:
 0<=cols->Zlength matrix=rows*cols->Binary matrix->Index rows row->Binary(Row cols matrix row).
Proof.
 intros Hcols Hlength Hbinary Hrow;unfold Binary,Row;apply Forall_forall.
 intros value Hin;apply in_map_iff in Hin;destruct Hin as[col[<- Hcol]].
 apply vertices_in in Hcol;[|assumption];apply binary_at;[assumption|].
 unfold Index in *;nia.
Qed.
Lemma source_dot_boolean row x count:
 Binary row->Binary x->Z.of_nat count<=Zlength row->Z.of_nat count<=Zlength x->
 SourceDot row x count=BoolZ(DotN(fun i=>AsBool(Znth i row 0))(ReadVector x)count).
Proof.
 intros Hrow Hx;induction count as[|count IH];intros Hrowlen Hxlen;[reflexivity|].
 cbn[SourceDot DotN].
 assert(Hr:Z.ltb(Z.of_nat count)(Zlength row)=true)by(apply Z.ltb_lt;lia).
 assert(Hx':Z.ltb(Z.of_nat count)(Zlength x)=true)by(apply Z.ltb_lt;lia).
 rewrite Hr,Hx';cbn[andb];rewrite IH by lia.
 replace(MulGF2(Znth(Z.of_nat count)row 0)(Znth(Z.of_nat count)x 0))with
  (BoolZ(andb(AsBool(Znth(Z.of_nat count)row 0))(AsBool(Znth(Z.of_nat count)x 0)))).
 - rewrite<-boolz_xor;apply f_equal;apply xorb_comm.
 - rewrite boolz_and;rewrite !binary_asbool by(apply binary_at;[assumption|lia]);reflexivity.
Qed.
Lemma source_row_dot rows cols matrix x row:
 0<=cols->Zlength matrix=rows*cols->Binary matrix->Zlength x=cols->Binary x->Index rows row->
 SourceDot(Row cols matrix row)x(Z.to_nat cols)=BoolZ(Dot cols(ReadMatrix cols matrix row)(ReadVector x)).
Proof.
 intros Hcols Hmlen Hmatrix Hxlen Hx Hrow.
 rewrite source_dot_boolean.
 - apply f_equal;apply dot_ext;intros index Hindex;unfold ReadMatrix.
   rewrite row_at by(unfold Index;rewrite Z2Nat.id in Hindex by assumption;assumption);reflexivity.
 - apply(row_binary rows);assumption.
 - assumption.
 - rewrite row_length by assumption;rewrite Z2Nat.id by assumption;lia.
 - rewrite Hxlen,Z2Nat.id by assumption;lia.
Qed.
Lemma boolz_injective a b:BoolZ a=BoolZ b->a=b.
Proof. destruct a,b;cbn[BoolZ];intros;try reflexivity;lia. Qed.
Theorem source_solution_bridge rows cols matrix rhs solution:
 Inputs rows cols matrix rhs->Zlength solution=cols->Binary solution->
 (SourceSolution rows cols matrix rhs solution<->
  Solves rows cols(ReadMatrix cols matrix)(ReadVector rhs)(ReadVector solution)).
Proof.
 intros[Hrows[Hcols[Hmlen[Hblen[Hmatrix Hrhs]]]]]Hslen Hsolution;split.
 - intros[_[_[_[_[_ Hsource]]]]]row Hrow.
   specialize(Hsource row Hrow).
   rewrite(source_row_dot rows cols matrix solution row)in Hsource by(try assumption;lia).
   apply boolz_injective.
   change(BoolZ(Dot cols(ReadMatrix cols matrix row)(ReadVector solution))=BoolZ(AsBool(Znth row rhs 0))).
   rewrite Hsource;rewrite binary_asbool;[reflexivity|apply binary_at;[assumption|unfold Index in Hrow;lia]].
 - intros Hsolves;split;[lia|];split;[assumption|];split;[assumption|];split;[assumption|];split;[assumption|].
   intros row Hrow;rewrite(source_row_dot rows cols matrix solution row)by(try assumption;lia).
   rewrite(Hsolves row Hrow);unfold ReadVector;apply binary_asbool.
   apply binary_at;[assumption|unfold Index in Hrow;lia].
Qed.
Lemma dot_terms_ext row x other y count:
 (forall index,0<=index<Z.of_nat count->andb(row index)(x index)=andb(other index)(y index))->
 DotN row x count=DotN other y count.
Proof.
 intros Heq;induction count as[|count IH];[reflexivity|].
 cbn[DotN];rewrite IH by(intros index Hi;apply Heq;lia).
 rewrite Heq by lia;reflexivity.
Qed.
Lemma dot_xor row other x count:
 DotN(fun index=>xorb(row index)(other index))x count=xorb(DotN row x count)(DotN other x count).
Proof.
 induction count as[|count IH];[reflexivity|].
 cbn[DotN];rewrite IH.
 destruct(DotN row x count),(DotN other x count),(row(Z.of_nat count)),(other(Z.of_nat count)),(x(Z.of_nat count));reflexivity.
Qed.
Lemma dot_zero row x count:(forall index,0<=index<Z.of_nat count->row index=false)->DotN row x count=false.
Proof.
 intros Hzero;induction count as[|count IH];[reflexivity|].
 cbn[DotN];rewrite IH by(intros index Hi;apply Hzero;lia).
 rewrite Hzero by lia;reflexivity.
Qed.
Lemma equivalent_refl rows cols matrix rhs:Equivalent rows cols matrix rhs matrix rhs.
Proof. intros x;reflexivity. Qed.
Lemma equivalent_sym rows cols first frhs second srhs:
 Equivalent rows cols first frhs second srhs->Equivalent rows cols second srhs first frhs.
Proof. intros H x;specialize(H x);tauto. Qed.
Lemma equivalent_trans rows cols first frhs second srhs third trhs:
 Equivalent rows cols first frhs second srhs->Equivalent rows cols second srhs third trhs->
 Equivalent rows cols first frhs third trhs.
Proof. intros Ha Hb x;specialize(Ha x);specialize(Hb x);tauto. Qed.
Lemma swap_index_self a b:SwapIndex a b a=b.
Proof. unfold SwapIndex;rewrite Z.eqb_refl;reflexivity. Qed.
Lemma swap_index_other a b index:index<>a->index<>b->SwapIndex a b index=index.
Proof.
 intros Ha Hb;unfold SwapIndex.
 assert(Ha':Z.eqb index a=false)by(apply Z.eqb_neq;assumption).
 assert(Hb':Z.eqb index b=false)by(apply Z.eqb_neq;assumption).
 rewrite Ha',Hb';reflexivity.
Qed.
Lemma swap_index_involutive a b index:SwapIndex a b(SwapIndex a b index)=index.
Proof.
 unfold SwapIndex;destruct(Z.eq_dec index a)as[->|Ha].
 - rewrite Z.eqb_refl;destruct(Z.eq_dec b a)as[->|Hb];[rewrite Z.eqb_refl;reflexivity|].
   assert(Hba:Z.eqb b a=false)by(apply Z.eqb_neq;assumption);rewrite Hba,Z.eqb_refl;reflexivity.
 - assert(Hia:Z.eqb index a=false)by(apply Z.eqb_neq;assumption);rewrite Hia.
   destruct(Z.eq_dec index b)as[->|Hb].
   + rewrite Z.eqb_refl,Z.eqb_refl;reflexivity.
   + assert(Hib:Z.eqb index b=false)by(apply Z.eqb_neq;assumption);rewrite Hib,Hia,Hib;reflexivity.
Qed.
Lemma swap_index_bounds rows a b index:
 Index rows a->Index rows b->Index rows index->Index rows(SwapIndex a b index).
Proof. intros Ha Hb Hi;unfold SwapIndex;destruct(Z.eqb index a),(Z.eqb index b);assumption. Qed.
Theorem swap_rows_equivalent rows cols matrix rhs a b:
 Index rows a->Index rows b->Equivalent rows cols matrix rhs(SwapRows matrix a b)(SwapVector rhs a b).
Proof.
 intros Ha Hb x;split.
 - intros H row Hrow;unfold SwapRows,SwapVector;apply H;apply swap_index_bounds;assumption.
 - intros H row Hrow;specialize(H(SwapIndex a b row)ltac:(apply swap_index_bounds;assumption)).
   unfold SwapRows,SwapVector in H;rewrite swap_index_involutive in H;assumption.
Qed.
Lemma add_row_same matrix target source col:
 AddRow matrix target source target col=xorb(matrix target col)(matrix source col).
Proof. unfold AddRow;rewrite Z.eqb_refl;reflexivity. Qed.
Lemma add_row_other matrix target source row col:row<>target->
 AddRow matrix target source row col=matrix row col.
Proof. intros Hne;unfold AddRow;assert(Htest:Z.eqb row target=false)by(apply Z.eqb_neq;assumption);rewrite Htest;reflexivity. Qed.
Theorem add_row_equivalent rows cols matrix rhs target source:
 Index rows target->Index rows source->target<>source->
 Equivalent rows cols matrix rhs(AddRow matrix target source)(AddRhs rhs target source).
Proof.
 intros Htarget Hsource Hne x;split.
 - intros H row Hrow;unfold AddRow,AddRhs;destruct(Z.eqb row target)eqn:Htest.
   + unfold Dot;rewrite dot_xor.
     change(xorb(Dot cols(matrix target)x)(Dot cols(matrix source)x)=xorb(rhs target)(rhs source)).
     rewrite(H target Htarget),(H source Hsource);reflexivity.
   + apply H;assumption.
 - intros H row Hrow;destruct(Z.eq_dec row target)as[->|Hother].
   + specialize(H target Htarget)as HtargetEq.
     specialize(H source Hsource)as HsourceEq.
     unfold AddRow,AddRhs in HtargetEq,HsourceEq;rewrite Z.eqb_refl in HtargetEq.
     assert(HsourceNe:Z.eqb source target=false)by(apply Z.eqb_neq;congruence);rewrite HsourceNe in HsourceEq.
     unfold Dot in HtargetEq;rewrite dot_xor in HtargetEq.
     change(Dot cols(matrix source)x=rhs source)in HsourceEq.
     change(xorb(Dot cols(matrix target)x)(Dot cols(matrix source)x)=xorb(rhs target)(rhs source))in HtargetEq.
     rewrite HsourceEq in HtargetEq.
     apply(xor_right_cancel(Dot cols(matrix target)x)(rhs target)(rhs source));assumption.
   + specialize(H row Hrow);unfold AddRow,AddRhs in H.
     assert(Htest:Z.eqb row target=false)by(apply Z.eqb_neq;assumption);rewrite Htest in H;assumption.
Qed.

Arguments echelon_rank {rows cols matrix rank cursor pivots} _.
Arguments echelon_cursor {rows cols matrix rank cursor pivots} _.
Arguments echelon_pivots {rows cols matrix rank cursor pivots} _ _ _.
Arguments echelon_remaining {rows cols matrix rank cursor pivots} _ _ _ _ _.
Lemma xor_false_right bit:xorb bit false=bit.
Proof. destruct bit;reflexivity. Qed.
Lemma set_pivot_same pivots row col:SetPivot pivots row col row=col.
Proof. unfold SetPivot;rewrite Z.eqb_refl;reflexivity. Qed.
Lemma set_pivot_other pivots row col other:other<>row->SetPivot pivots row col other=pivots other.
Proof.
 intros Hne;unfold SetPivot;assert(Htest:Z.eqb other row=false)by(apply Z.eqb_neq;assumption).
 rewrite Htest;reflexivity.
Qed.
Theorem echelon_initial rows cols matrix pivots:
 0<=rows->0<=cols->Echelon rows cols matrix 0 0 pivots.
Proof. intros Hr Hc;constructor;unfold Index;intros;try lia. Qed.
Theorem echelon_skip rows cols matrix rank cursor pivots:
 Echelon rows cols matrix rank cursor pivots->cursor<cols->
 (forall row,rank<=row<rows->matrix row cursor=false)->
 Echelon rows cols matrix rank(cursor+1)pivots.
Proof.
 intros Hstate Hcursor Hzero;constructor.
 - exact(echelon_rank Hstate).
 - pose proof(echelon_cursor Hstate);lia.
 - intros row Hrow;destruct(echelon_pivots Hstate row Hrow)as[Hpivot[Hself[Hothers Hleft]]].
   split;[unfold Index in *;lia|];auto.
 - intros row col Hrow Hcol;destruct(Z_lt_dec col cursor).
   + apply(echelon_remaining Hstate);[assumption|unfold Index in *;lia].
   + assert(col=cursor)by(unfold Index in *;lia);subst;apply Hzero;assumption.
Qed.
Lemma swap_before rank pivot row:rank<=pivot->row<rank->SwapIndex rank pivot row=row.
Proof. intros;apply swap_index_other;lia. Qed.
Lemma swap_after rows rank pivot row:rank<=pivot<rows->rank<=row<rows->
 rank<=SwapIndex rank pivot row<rows.
Proof. intros;unfold SwapIndex;destruct(Z.eqb row rank),(Z.eqb row pivot);lia. Qed.
Theorem echelon_swap rows cols matrix rank cursor pivots pivot:
 Echelon rows cols matrix rank cursor pivots->rank<=pivot<rows->
 Echelon rows cols(SwapRows matrix rank pivot)rank cursor pivots.
Proof.
 intros Hstate Hp;constructor.
 - exact(echelon_rank Hstate).
 - exact(echelon_cursor Hstate).
 - intros row Hrow;destruct(echelon_pivots Hstate row Hrow)as[Hcol[Hself[Hothers Hleft]]].
   split;[assumption|];split.
   + unfold SwapRows;rewrite swap_before by(unfold Index in Hrow;lia);assumption.
   + split.
     * intros other Hother Hne;unfold SwapRows;apply Hothers.
       -- apply swap_index_bounds;unfold Index in *;pose proof(echelon_rank Hstate);lia.
       -- destruct(Z_lt_dec other rank).
          ++ rewrite swap_before by lia;assumption.
          ++ pose proof(swap_after rows rank pivot other Hp ltac:(unfold Index in Hother;lia)).
             unfold Index in Hrow;lia.
     * intros col Hleftcol;unfold SwapRows;rewrite swap_before by(unfold Index in Hrow;lia);apply Hleft;assumption.
 - intros row col Hrow Hcol;unfold SwapRows;apply(echelon_remaining Hstate).
   + apply swap_after;assumption.
   + assumption.
Qed.
Lemma add_row_left rows cols matrix rank cursor pivots target row col:
 Echelon rows cols matrix rank cursor pivots->rank<rows->Index cursor col->
 AddRow matrix target rank row col=matrix row col.
Proof.
 intros Hstate Hrank Hcol;unfold AddRow;destruct(Z.eqb row target)eqn:Htest;[|reflexivity].
 apply Z.eqb_eq in Htest;subst row.
 rewrite(echelon_remaining Hstate rank col)by(pose proof(echelon_rank Hstate);lia||assumption).
 apply xor_false_right.
Qed.
Theorem echelon_add rows cols matrix rank cursor pivots target:
 Echelon rows cols matrix rank cursor pivots->rank<rows->
 Echelon rows cols(AddRow matrix target rank)rank cursor pivots.
Proof.
 intros Hstate Hrank;constructor.
 - exact(echelon_rank Hstate).
 - exact(echelon_cursor Hstate).
 - intros row Hrow;destruct(echelon_pivots Hstate row Hrow)as[Hpivot[Hself[Hothers Hleft]]].
   split;[assumption|];split.
   + rewrite(add_row_left rows cols matrix rank cursor pivots)by assumption;assumption.
   + split.
     * intros other Hother Hne;rewrite(add_row_left rows cols matrix rank cursor pivots)by assumption;apply Hothers;assumption.
     * intros col Hcol;rewrite(add_row_left rows cols matrix rank cursor pivots)by(try assumption;unfold Index in *;lia).
       apply Hleft;assumption.
 - intros row col Hrow Hcol;rewrite(add_row_left rows cols matrix rank cursor pivots)by assumption.
   apply(echelon_remaining Hstate);assumption.
Qed.
Lemma add_row_source matrix target source col:target<>source->
 AddRow matrix target source source col=matrix source col.
Proof. intros;apply add_row_other;congruence. Qed.
Lemma add_row_pivot_zero matrix target source col:
 matrix target col=true->matrix source col=true->AddRow matrix target source target col=false.
Proof. intros;rewrite add_row_same;rewrite H,H0;reflexivity. Qed.
Theorem echelon_extend rows cols matrix rank cursor pivots:
 Echelon rows cols matrix rank cursor pivots->rank<rows->cursor<cols->
 PivotColumn rows matrix rank cursor->
 Echelon rows cols matrix(rank+1)(cursor+1)(SetPivot pivots rank cursor).
Proof.
 intros Hstate Hrank Hcursor[Hself Hcross];constructor.
 - pose proof(echelon_rank Hstate);lia.
 - pose proof(echelon_cursor Hstate);lia.
 - intros row Hrow;destruct(Z.eq_dec row rank)as[->|Hne].
   + rewrite set_pivot_same;split;[unfold Index;pose proof(echelon_cursor Hstate);lia|].
     split;[assumption|];split;[assumption|].
     intros col Hcol;apply(echelon_remaining Hstate);[lia|exact Hcol].
   + rewrite set_pivot_other by assumption.
     assert(Hold:Index rank row)by(unfold Index in *;lia).
     destruct(echelon_pivots Hstate row Hold)as[Hpivot[Hp[Hothers Hleft]]].
     split;[unfold Index in *;lia|];auto.
 - intros row col Hrow Hcol;destruct(Z_lt_dec col cursor).
   + apply(echelon_remaining Hstate);[lia|unfold Index in *;lia].
   + assert(col=cursor)by(unfold Index in *;lia);subst.
     pose proof(echelon_rank Hstate);apply Hcross;unfold Index in *;lia.
Qed.

Lemma pivot_list_in rank pivots col:0<=rank->
 (In col(PivotList rank pivots)<->exists row,Index rank row /\pivots row=col).
Proof.
 intros Hrank;unfold PivotList;rewrite in_map_iff;split.
 - intros[row[Hvalue Hin]];exists row;split;[apply vertices_in;assumption|assumption].
 - intros[row[Hrow Hvalue]];exists row;split;[assumption|apply vertices_in;assumption].
Qed.
Lemma set_bit_same x index value:SetBit x index value index=value.
Proof. unfold SetBit;rewrite Z.eqb_refl;reflexivity. Qed.
Lemma set_bit_other x index value other:other<>index->SetBit x index value other=x other.
Proof.
 intros Hne;unfold SetBit;assert(Htest:Z.eqb other index=false)by(apply Z.eqb_neq;assumption).
 rewrite Htest;reflexivity.
Qed.
Lemma support_set cols pivots x index value:
 Support cols pivots x->In index pivots->Support cols pivots(SetBit x index value).
Proof.
 intros Hsupport Hin col Hcol Hnot;rewrite set_bit_other;[apply Hsupport;assumption|].
 intros Heq;subst;contradiction.
Qed.
Lemma dot_setbit_zero row x index value count:row index=false->
 DotN row(SetBit x index value)count=DotN row x count.
Proof.
 intros Hzero;apply dot_terms_ext;intros col Hcol;destruct(Z.eq_dec col index)as[->|Hne].
 - rewrite Hzero;reflexivity.
 - rewrite set_bit_other by assumption;reflexivity.
Qed.
Lemma dot_only_bit row index value count:0<=index->
 DotN row(OnlyBit index value)count=
 if Z.ltb index(Z.of_nat count)then andb(row index)value else false.
Proof.
 intros Hindex;induction count as[|count IH].
 - assert(Htest:Z.ltb index 0=false)by(apply Z.ltb_ge;lia).
   change(false=if Z.ltb index 0 then andb(row index)value else false);rewrite Htest;reflexivity.
 - cbn[DotN];rewrite IH;unfold OnlyBit.
   destruct(Z.eqb_spec(Z.of_nat count)index)as[Heq|Hne].
   + subst index;rewrite Z.ltb_irrefl.
     assert(Hnext:Z.ltb(Z.of_nat count)(Z.of_nat(S count))=true)by(apply Z.ltb_lt;lia).
     rewrite Hnext;reflexivity.
   + destruct(Z.ltb_spec index(Z.of_nat count))as[Hlt|Hge].
     * assert(Hnext:Z.ltb index(Z.of_nat(S count))=true)by(apply Z.ltb_lt;lia).
       rewrite Hnext,andb_false_r;apply xor_false_right.
     * assert(Hnext:Z.ltb index(Z.of_nat(S count))=false)by(apply Z.ltb_ge;lia).
       rewrite Hnext,andb_false_r;reflexivity.
Qed.
Theorem dot_supported_pivot cols row pivots x pivot:
 Index cols pivot->Support cols pivots x->row pivot=true->
 (forall col,Index cols col->In col pivots->col<>pivot->row col=false)->
 Dot cols row x=x pivot.
Proof.
 intros Hp Hsupport Hself Hothers;unfold Dot.
 transitivity(DotN row(OnlyBit pivot(x pivot))(Z.to_nat cols)).
 - apply dot_terms_ext;intros col Hcol.
   assert(Hvalid:Index cols col)by(unfold Index in *;rewrite Z2Nat.id in Hcol by lia;assumption).
   destruct(Z.eq_dec col pivot)as[->|Hne].
   + unfold OnlyBit;rewrite Z.eqb_refl;reflexivity.
   + unfold OnlyBit;assert(Htest:Z.eqb col pivot=false)by(apply Z.eqb_neq;assumption);rewrite Htest.
     destruct(in_dec Z.eq_dec col pivots)as[Hin|Hnot].
     * rewrite Hothers by assumption;reflexivity.
     * rewrite Hsupport by assumption;destruct(row col);reflexivity.
 - rewrite dot_only_bit by(unfold Index in Hp;lia).
   assert(Htest:Z.ltb pivot(Z.of_nat(Z.to_nat cols))=true)by(apply Z.ltb_lt;rewrite Z2Nat.id by(unfold Index in Hp;lia);exact(proj2 Hp)).
   rewrite Htest,Hself;reflexivity.
Qed.
Theorem echelon_pivot_dot rows cols matrix rank cursor pivots row x:
 Echelon rows cols matrix rank cursor pivots->Index rank row->
 Support cols(PivotList rank pivots)x->Dot cols(matrix row)x=x(pivots row).
Proof.
 intros Hstate Hrow Hsupport;destruct(echelon_pivots Hstate row Hrow)as[Hp[Hself[Hcross Hleft]]].
 apply(dot_supported_pivot cols(matrix row)(PivotList rank pivots));[unfold Index in *;pose proof(echelon_cursor Hstate);lia|assumption|assumption|].
 intros col Hcol Hin Hne;apply pivot_list_in in Hin;[|pose proof(echelon_rank Hstate);lia].
 destruct Hin as[other[Hother Heq]];subst col.
 destruct(echelon_pivots Hstate other Hother)as[_[_[HotherCross _]]].
 apply HotherCross;[unfold Index in *;pose proof(echelon_rank Hstate);lia|congruence].
Qed.
Theorem echelon_finished_zero rows cols matrix rank cursor pivots row:
 Echelon rows cols matrix rank cursor pivots->(cursor=cols \/rank=rows)->rank<=row<rows->
 forall col,Index cols col->matrix row col=false.
Proof.
 intros Hstate[Hcols|Hrows]Hrow col Hcol;[subst cursor;apply(echelon_remaining Hstate);assumption|lia].
Qed.
Theorem output_initial rows cols matrix rhs rank pivots:
 OutputPrefix rows cols matrix rhs rank pivots 0(fun _=>false).
Proof. split;[intros col Hcol Hnot;reflexivity|intros row Hrow;unfold Index in Hrow;lia]. Qed.
Theorem output_pivot_step rows cols matrix rhs rank cursor pivots row solution:
 Echelon rows cols matrix rank cursor pivots->Index rank row->
 OutputPrefix rows cols matrix rhs rank pivots row solution->
 OutputPrefix rows cols matrix rhs rank pivots(row+1)(SetBit solution(pivots row)(rhs row)).
Proof.
 intros Hstate Hrow[Hsupport Hsolved].
 assert(Hin:In(pivots row)(PivotList rank pivots)).
 { apply pivot_list_in;[pose proof(echelon_rank Hstate);lia|exists row;auto]. }
 assert(Hsupport':Support cols(PivotList rank pivots)(SetBit solution(pivots row)(rhs row)))by(apply support_set;assumption).
 split;[assumption|];intros other Hother;destruct(Z.eq_dec other row)as[->|Hne].
 - rewrite(echelon_pivot_dot rows cols matrix rank cursor pivots)by assumption.
   apply set_bit_same.
 - unfold Dot;rewrite dot_setbit_zero.
   + apply Hsolved;unfold Index in *;lia.
   + destruct(echelon_pivots Hstate row Hrow)as[_[_[Hcross _]]];apply Hcross.
     * unfold Index in *;pose proof(echelon_rank Hstate);lia.
     * assumption.
Qed.
Theorem output_zero_step rows cols matrix rhs rank pivots row solution:
 0<=cols->OutputPrefix rows cols matrix rhs rank pivots row solution->
 (forall col,Index cols col->matrix row col=false)->rhs row=false->
 OutputPrefix rows cols matrix rhs rank pivots(row+1)solution.
Proof.
 intros Hcols[Hsupport Hsolved]Hzero Hrhs;split;[assumption|].
 intros other Hother;destruct(Z.eq_dec other row)as[->|Hne].
 - rewrite Hrhs;unfold Dot;apply dot_zero;intros col Hcol;apply Hzero.
   unfold Index;rewrite Z2Nat.id in Hcol by assumption;assumption.
 - apply Hsolved;unfold Index in *;lia.
Qed.
Theorem output_complete rows cols matrix rhs rank pivots solution:
 OutputPrefix rows cols matrix rhs rank pivots rows solution->Solves rows cols matrix rhs solution.
Proof. intros[_ Hsolved];assumption. Qed.
Theorem zero_row_unsatisfiable rows cols matrix rhs row:
 0<=cols->Index rows row->(forall col,Index cols col->matrix row col=false)->rhs row=true->
 forall x,~Solves rows cols matrix rhs x.
Proof.
 intros Hcols Hrow Hzero Hrhs x Hsolution;specialize(Hsolution row Hrow).
 unfold Dot in Hsolution;rewrite dot_zero in Hsolution.
 - rewrite Hrhs in Hsolution;discriminate.
 - intros col Hcol;apply Hzero;unfold Index;rewrite Z2Nat.id in Hcol by assumption;assumption.
Qed.
Theorem answer_success rows cols original orhs matrix rhs solution:
 Inputs rows cols original orhs->Zlength solution=cols->Binary solution->
 Equivalent rows cols(ReadMatrix cols original)(ReadVector orhs)matrix rhs->
 Solves rows cols matrix rhs(ReadVector solution)->Answer rows cols original orhs solution 1.
Proof.
 intros Hinput Hlen Hbinary Hequiv Hsolved;left;split;[reflexivity|].
 apply(source_solution_bridge rows cols original orhs solution Hinput Hlen Hbinary).
 apply(proj2(Hequiv(ReadVector solution)));assumption.
Qed.
Theorem answer_failure rows cols original orhs matrix rhs solution row:
 Inputs rows cols original orhs->
 Equivalent rows cols(ReadMatrix cols original)(ReadVector orhs)matrix rhs->
 Index rows row->(forall col,Index cols col->matrix row col=false)->rhs row=true->
 Answer rows cols original orhs solution 0.
Proof.
 intros Hinput Hequiv Hrow Hzero Hrhs;right;split;[reflexivity|].
 intros candidate Hlen Hbinary Hsource.
 pose proof(proj1(source_solution_bridge rows cols original orhs candidate Hinput Hlen Hbinary)Hsource)as Horiginal.
 pose proof(proj1(Hequiv(ReadVector candidate))Horiginal)as Hcurrent.
 assert(Hcols:0<=cols)by(destruct Hinput as[_[Hcols _]];lia).
 exact(zero_row_unsatisfiable rows cols matrix rhs row Hcols Hrow Hzero Hrhs(ReadVector candidate)Hcurrent).
Qed.

Lemma binary_write values index value:
 Binary values->0<=index<Zlength values->BinaryValue value->Binary(replace_Znth index value values).
Proof.
 intros Hbinary Hindex Hvalue;unfold Binary;apply Forall_forall;intros element Hin.
 destruct(In_nth _ _ 0 Hin)as[k[Hk Helement]].
 assert(Hother:0<=Z.of_nat k<Zlength values)by(rewrite<-(Zlength_replace_Znth values index value);rewrite Zlength_correct;lia).
 replace element with(Znth(Z.of_nat k)(replace_Znth index value values)0)by(unfold Znth;rewrite Nat2Z.id;assumption).
 destruct(Z.eq_dec(Z.of_nat k)index)as[Heq|Hne].
 - rewrite Heq;rewrite Znth_replace_Znth_Same by assumption;assumption.
 - rewrite Znth_replace_Znth_Diff by lia;apply binary_at;assumption.
Qed.
Lemma flat_index_injective cols row col other index:
 Index cols col->Index cols index->row*cols+col=other*cols+index->row=other /\col=index.
Proof.
 intros Hcol Hindex Heq;unfold Index in *.
 assert(Hrow:row=other)by(destruct(Z_lt_dec row other);[nia|destruct(Z_lt_dec other row);nia]).
 subst;split;[reflexivity|lia].
Qed.
Lemma cell_same matrix row col value:Cell matrix row col value row col=value.
Proof. unfold Cell;rewrite !Z.eqb_refl;reflexivity. Qed.
Lemma cell_other_row matrix row col value other index:other<>row->
 Cell matrix row col value other index=matrix other index.
Proof.
 intros Hne;unfold Cell;assert(Htest:Z.eqb other row=false)by(apply Z.eqb_neq;assumption).
 rewrite Htest;reflexivity.
Qed.
Lemma cell_other_col matrix row col value other index:index<>col->
 Cell matrix row col value other index=matrix other index.
Proof.
 intros Hne;unfold Cell;assert(Htest:Z.eqb index col=false)by(apply Z.eqb_neq;assumption).
 rewrite Htest,andb_false_r;reflexivity.
Qed.
Theorem read_matrix_write rows cols values row col value other index:
 Zlength values=rows*cols->Index rows row->Index cols col->Index rows other->Index cols index->
 ReadMatrix cols(replace_Znth(row*cols+col)value values)other index=
 Cell(ReadMatrix cols values)row col(AsBool value)other index.
Proof.
 intros Hlen Hrow Hcol Hother Hindex.
 destruct(Z.eq_dec other row)as[->|Hr];destruct(Z.eq_dec index col)as[->|Hc].
 - rewrite cell_same;unfold ReadMatrix;rewrite Znth_replace_Znth_Same by(unfold Index in *;nia);reflexivity.
 - rewrite cell_other_col by assumption;unfold ReadMatrix;rewrite Znth_replace_Znth_Diff.
   + reflexivity.
   + unfold Index in *;nia.
   + unfold Index in *;nia.
   + intros Heq;destruct(flat_index_injective cols row col row index Hcol Hindex Heq);congruence.
 - rewrite cell_other_row by assumption;unfold ReadMatrix;rewrite Znth_replace_Znth_Diff.
   + reflexivity.
   + unfold Index in *;nia.
   + unfold Index in *;nia.
   + intros Heq;destruct(flat_index_injective cols row col other col Hcol Hindex Heq);congruence.
 - rewrite cell_other_row by assumption;unfold ReadMatrix;rewrite Znth_replace_Znth_Diff.
   + reflexivity.
   + unfold Index in *;nia.
   + unfold Index in *;nia.
   + intros Heq;destruct(flat_index_injective cols row col other index Hcol Hindex Heq);congruence.
Qed.
Theorem read_vector_write values index value other:
 0<=index<Zlength values->0<=other<Zlength values->
 ReadVector(replace_Znth index value values)other=SetBit(ReadVector values)index(AsBool value)other.
Proof.
 intros Hi Ho;destruct(Z.eq_dec other index)as[->|Hne].
 - rewrite set_bit_same;unfold ReadVector;rewrite Znth_replace_Znth_Same by assumption;reflexivity.
 - rewrite set_bit_other by assumption;unfold ReadVector;rewrite Znth_replace_Znth_Diff by lia;reflexivity.
Qed.
Theorem swap_progress_initial rows cols matrix a b:SwapProgress rows cols matrix matrix a b 0.
Proof.
 intros row col Hrow Hcol;assert(Htest:Z.ltb col 0=false)by(apply Z.ltb_ge;unfold Index in Hcol;lia).
 rewrite Htest;reflexivity.
Qed.
Theorem swap_progress_step rows cols before current a b processed:
 SwapProgress rows cols before current a b processed->Index cols processed->
 SwapProgress rows cols before
  (Cell(Cell current a processed(before b processed))b processed(before a processed))a b(processed+1).
Proof.
 intros Hprogress Hp row col Hrow Hcol.
 destruct(Z.eq_dec col processed)as[->|Hne].
 - assert(Htest:Z.ltb processed(processed+1)=true)by(apply Z.ltb_lt;lia);rewrite Htest.
   destruct(Z.eq_dec row b)as[->|Hrb].
   + rewrite cell_same;unfold SwapRows,SwapIndex.
     destruct(Z.eqb_spec b a)as[->|Hba];[reflexivity|rewrite Z.eqb_refl;reflexivity].
   + rewrite cell_other_row by assumption;destruct(Z.eq_dec row a)as[->|Hra].
     * rewrite cell_same;unfold SwapRows;rewrite swap_index_self;reflexivity.
     * rewrite cell_other_row by assumption;unfold SwapRows;rewrite swap_index_other by assumption.
       rewrite Hprogress by assumption;rewrite Z.ltb_irrefl;reflexivity.
 - rewrite !cell_other_col by assumption;rewrite Hprogress by assumption.
   destruct(Z.ltb_spec col processed);destruct(Z.ltb_spec col(processed+1));try reflexivity;lia.
Qed.
Theorem swap_progress_complete rows cols before current a b:
 SwapProgress rows cols before current a b cols->
 forall row col,Index rows row->Index cols col->current row col=SwapRows before a b row col.
Proof.
 intros Hprogress row col Hrow Hcol;rewrite Hprogress by assumption.
 assert(Htest:Z.ltb col cols=true)by(apply Z.ltb_lt;exact(proj2 Hcol));rewrite Htest;reflexivity.
Qed.

Theorem add_progress_initial rows cols matrix target source start:
 AddProgress rows cols matrix matrix target source start start.
Proof.
 intros row col Hrow Hcol;unfold AddProgress.
 destruct(Z.eqb row target)eqn:Hr;destruct(Z.leb start col)eqn:Hs;
 destruct(Z.ltb col start)eqn:Hc;cbn;try reflexivity.
 apply Z.leb_le in Hs;apply Z.ltb_lt in Hc;lia.
Qed.
Theorem add_progress_step rows cols before current target source start processed:
 AddProgress rows cols before current target source start processed->start<=processed->Index cols processed->
 AddProgress rows cols before
 (Cell current target processed(xorb(before target processed)(before source processed)))target source start(processed+1).
Proof.
 intros Hprogress Hstart Hp row col Hrow Hcol;destruct(Z.eq_dec col processed)as[->|Hne].
 - assert(Hlow:Z.leb start processed=true)by(apply Z.leb_le;assumption).
   assert(Hhigh:Z.ltb processed(processed+1)=true)by(apply Z.ltb_lt;lia);rewrite Hlow,Hhigh.
   destruct(Z.eq_dec row target)as[->|Hrowne].
   + rewrite cell_same,Z.eqb_refl;reflexivity.
   + rewrite cell_other_row by assumption;rewrite Hprogress by assumption.
     assert(Htest:Z.eqb row target=false)by(apply Z.eqb_neq;assumption);rewrite Htest;reflexivity.
 - rewrite cell_other_col by assumption;rewrite Hprogress by assumption.
   destruct(Z.ltb_spec col processed);destruct(Z.ltb_spec col(processed+1));try reflexivity;lia.
Qed.
Theorem add_progress_complete rows cols before current target source start:
 AddProgress rows cols before current target source start cols->
 (forall col,Index cols col->col<start->before source col=false)->
 forall row col,Index rows row->Index cols col->current row col=AddRow before target source row col.
Proof.
 intros Hprogress Hzero row col Hrow Hcol;rewrite Hprogress by assumption.
 assert(Hhigh:Z.ltb col cols=true)by(apply Z.ltb_lt;exact(proj2 Hcol));rewrite Hhigh.
 unfold AddRow;destruct(Z.eqb_spec row target)as[->|Hne];cbn[andb];[|reflexivity].
 destruct(Z.leb_spec start col)as[Hlow|Hlow];[reflexivity|].
 rewrite Hzero by(try assumption;lia);symmetry;apply xor_false_right.
Qed.
Theorem read_swap_cells rows cols values a b col row index:
 Zlength values=rows*cols->Index rows a->Index rows b->Index cols col->Index rows row->Index cols index->
 ReadMatrix cols(SwapCells cols values a b col)row index=
 Cell(Cell(ReadMatrix cols values)a col(ReadMatrix cols values b col))b col(ReadMatrix cols values a col)row index.
Proof.
 intros Hlen Ha Hb Hcol Hrow Hindex;unfold SwapCells.
 rewrite(read_matrix_write rows cols)by(try assumption;rewrite Zlength_replace_Znth;assumption).
 unfold Cell;destruct(andb(Z.eqb row b)(Z.eqb index col));[reflexivity|].
 rewrite(read_matrix_write rows cols)by assumption;reflexivity.
Qed.
Theorem swap_cells_binary rows cols values a b col:
 Zlength values=rows*cols->Binary values->Index rows a->Index rows b->Index cols col->
 Binary(SwapCells cols values a b col).
Proof.
 intros Hlen Hbinary Ha Hb Hcol;unfold SwapCells;apply binary_write.
 - apply binary_write;[assumption|unfold Index in *;nia|apply binary_at;[assumption|unfold Index in *;nia]].
 - rewrite Zlength_replace_Znth;unfold Index in *;nia.
 - apply binary_at;[assumption|unfold Index in *;nia].
Qed.
Theorem swap_array_step rows cols original current a b processed:
 Zlength current=rows*cols->Index rows a->Index rows b->Index cols processed->
 SwapProgress rows cols(ReadMatrix cols original)(ReadMatrix cols current)a b processed->
 SwapProgress rows cols(ReadMatrix cols original)(ReadMatrix cols(SwapCells cols current a b processed))a b(processed+1).
Proof.
 intros Hlen Ha Hb Hp Hprogress row col Hrow Hcol.
 rewrite(read_swap_cells rows cols)by assumption.
 assert(Haold:ReadMatrix cols current a processed=ReadMatrix cols original a processed).
 { rewrite Hprogress by assumption;rewrite Z.ltb_irrefl;reflexivity. }
 assert(Hbold:ReadMatrix cols current b processed=ReadMatrix cols original b processed).
 { rewrite Hprogress by assumption;rewrite Z.ltb_irrefl;reflexivity. }
 rewrite Haold,Hbold;apply(swap_progress_step rows cols);assumption.
Qed.
Theorem xor_array_read rows cols values target source col row index:
 Zlength values=rows*cols->Binary values->Index rows target->Index rows source->Index cols col->Index rows row->Index cols index->
 ReadMatrix cols(replace_Znth(target*cols+col)(Z.lxor(Znth(target*cols+col)values 0)(Znth(source*cols+col)values 0))values)row index=
 Cell(ReadMatrix cols values)target col(xorb(ReadMatrix cols values target col)(ReadMatrix cols values source col))row index.
Proof.
 intros Hlen Hbinary Htarget Hsource Hcol Hrow Hindex.
 rewrite(read_matrix_write rows cols)by assumption.
 rewrite binary_xor by(apply binary_at;[assumption|unfold Index in *;nia]).
 rewrite boolz_asbool;reflexivity.
Qed.
Theorem xor_array_binary rows cols values target source col:
 Zlength values=rows*cols->Binary values->Index rows target->Index rows source->Index cols col->
 Binary(replace_Znth(target*cols+col)(Z.lxor(Znth(target*cols+col)values 0)(Znth(source*cols+col)values 0))values).
Proof.
 intros Hlen Hbinary Htarget Hsource Hcol;apply binary_write;[assumption|unfold Index in *;nia|].
 rewrite binary_xor by(apply binary_at;[assumption|unfold Index in *;nia]);apply boolz_binary.
Qed.
Theorem xor_array_step rows cols original current target source start processed:
 Zlength current=rows*cols->Binary current->Index rows target->Index rows source->Index cols processed->start<=processed->
 AddProgress rows cols(ReadMatrix cols original)(ReadMatrix cols current)target source start processed->
 AddProgress rows cols(ReadMatrix cols original)
 (ReadMatrix cols(replace_Znth(target*cols+processed)
  (Z.lxor(Znth(target*cols+processed)current 0)(Znth(source*cols+processed)current 0))current))target source start(processed+1).
Proof.
 intros Hlen Hbinary Htarget Hsource Hp Hstart Hprogress row col Hrow Hcol.
 rewrite(xor_array_read rows cols)by assumption.
 assert(Hold:forall r,Index rows r->ReadMatrix cols current r processed=ReadMatrix cols original r processed).
 { intros r Hr;rewrite Hprogress by assumption;rewrite Z.ltb_irrefl,andb_false_r,andb_false_r;reflexivity. }
 rewrite Hold by assumption;rewrite Hold by assumption;apply(add_progress_step rows cols);assumption.
Qed.

Theorem gauss_initial rows cols matrix rhs pivots:
 Inputs rows cols matrix rhs->Gauss rows cols matrix rhs matrix rhs 0 0 pivots.
Proof.
 intros Hinputs;split;[assumption|];split;[apply equivalent_refl|].
 destruct Hinputs as[Hrows[Hcols _]];apply echelon_initial;lia.
Qed.
Lemma binary_land_nonzero values index:
 Binary values->0<=index<Zlength values->Z.land(Znth index values 0)1<>0->Znth index values 0=1.
Proof.
 intros Hb Hi Htest;pose proof(binary_at values index Hb Hi)as Hvalue.
 rewrite binary_land_one in Htest by assumption;destruct Hvalue;lia.
Qed.
Lemma column_zero_initial cols matrix col row:ColumnZero cols matrix col row row.
Proof. intros other Hother;lia. Qed.
Lemma row_zero_initial cols matrix row:RowZero cols matrix row 0.
Proof. intros col Hcol;lia. Qed.
Lemma zeros_length count:0<=count->Zlength(Zeros count)=count.
Proof. intros Hcount;unfold Zeros;rewrite Zlength_correct,repeat_length,Z2Nat.id by assumption;reflexivity. Qed.
Lemma zeros_binary count:Binary(Zeros count).
Proof. unfold Binary,Zeros;induction(Z.to_nat count);constructor;[left;reflexivity|assumption]. Qed.
Lemma zero_repeat_nth count index:nth index(repeat 0 count)0=0.
Proof. revert index;induction count;intros[|index];cbn;auto. Qed.
Lemma zeros_read count index:ReadVector(Zeros count)index=false.
Proof. unfold ReadVector,Zeros,Znth;rewrite zero_repeat_nth;reflexivity. Qed.
Lemma zeros_step count:0<=count->Zeros count++[0]=Zeros(count+1).
Proof.
 intros Hcount;unfold Zeros.
 replace(Z.to_nat(count+1))with(Z.to_nat count+1)%nat by lia.
 rewrite repeat_app;reflexivity.
Qed.
Theorem output_state_initial rows cols original orhs matrix rhs rank pivots:
 0<=cols->Finished rows cols original orhs matrix rhs rank pivots->
 OutputState rows cols original orhs matrix rhs(Zeros cols)rank pivots 0.
Proof.
 intros Hcols Hfinished;split;[assumption|];split;[apply zeros_length;assumption|];split;[apply zeros_binary|].
 split;[intros col Hcol Hnot;apply zeros_read|intros row Hrow;unfold Index in Hrow;lia].
Qed.
Theorem output_state_success rows cols original orhs matrix rhs solution rank pivots:
 Inputs rows cols original orhs->OutputState rows cols original orhs matrix rhs solution rank pivots rows->
 Answer rows cols original orhs solution 1.
Proof.
 intros Hinputs[[cursor[[Hcurrent[Heq Hechelon]]Hfinished]][Hlen[Hbinary Houtput]]].
 apply(answer_success rows cols original orhs(ReadMatrix cols matrix)(ReadVector rhs));try assumption.
 apply(output_complete rows cols(ReadMatrix cols matrix)(ReadVector rhs)rank pivots);assumption.
Qed.
Theorem output_state_failure rows cols original orhs matrix rhs solution rank pivots row:
 Inputs rows cols original orhs->OutputState rows cols original orhs matrix rhs solution rank pivots row->
 Index rows row->RowZero cols matrix row cols->Z.land(Znth row rhs 0)1<>0->
 Answer rows cols original orhs solution 0.
Proof.
 intros Hinputs[[cursor[[Hcurrent[Heq Hechelon]]Hfinished]][Hlen[Hbinary Houtput]]]Hrow Hzero Htest.
 destruct Hcurrent as[Hrows[Hcols[Hmlen[Hrlen[Hmat Hr]]]]].
 assert(Hrhs:ReadVector rhs row=true).
 { unfold ReadVector;rewrite(binary_land_nonzero rhs row Hr ltac:(unfold Index in Hrow;lia)Htest);reflexivity. }
 apply(answer_failure rows cols original orhs(ReadMatrix cols matrix)(ReadVector rhs)solution row);try assumption.
Qed.

Lemma binary_land_zero values index:
 Binary values->0<=index<Zlength values->Z.land(Znth index values 0)1=0->AsBool(Znth index values 0)=false.
Proof.
 intros Hb Hi Htest;rewrite binary_land_one in Htest by(apply binary_at;assumption).
 rewrite Htest;reflexivity.
Qed.
Theorem column_zero_step cols matrix col first last:
 ColumnZero cols matrix col first last->ReadMatrix cols matrix last col=false->
 ColumnZero cols matrix col first(last+1).
Proof.
 intros Hz Hlast row Hrow;destruct(Z.eq_dec row last)as[->|Hne];[assumption|apply Hz;lia].
Qed.
Theorem row_zero_step cols matrix row last:
 RowZero cols matrix row last->ReadMatrix cols matrix row last=false->RowZero cols matrix row(last+1).
Proof.
 intros Hz Hlast col Hcol;destruct(Z.eq_dec col last)as[->|Hne];[assumption|apply Hz;lia].
Qed.
Theorem gauss_skip rows cols original orhs matrix rhs rank cursor pivots:
 Gauss rows cols original orhs matrix rhs rank cursor pivots->cursor<cols->
 ColumnZero cols matrix cursor rank rows->Gauss rows cols original orhs matrix rhs rank(cursor+1)pivots.
Proof.
 intros[Hi[Heq He]]Hcursor Hzero;split;[assumption|];split;[assumption|].
 apply echelon_skip;assumption.
Qed.
Theorem gauss_extend rows cols original orhs matrix rhs rank cursor pivots:
 Eliminating rows cols original orhs matrix rhs rank cursor pivots rows->rank<rows->cursor<cols->
 Gauss rows cols original orhs matrix rhs(rank+1)(cursor+1)(SetPivot pivots rank cursor).
Proof.
 intros[[Hi[Heq He]][Hself Hcross]]Hr Hc;split;[assumption|];split;[assumption|].
 apply echelon_extend;try assumption;split;assumption.
Qed.
Theorem gauss_finished rows cols original orhs matrix rhs rank cursor pivots:
 Gauss rows cols original orhs matrix rhs rank cursor pivots->(cursor>=cols \/rank>=rows)->
 Finished rows cols original orhs matrix rhs rank pivots.
Proof.
 intros Hg Hdone;exists cursor;split;[assumption|].
 destruct Hg as[_[_ He]];pose proof(echelon_rank He);pose proof(echelon_cursor He);lia.
Qed.
Theorem eliminating_keep rows cols original orhs matrix rhs rank cursor pivots row:
 Eliminating rows cols original orhs matrix rhs rank cursor pivots row->
 (row=rank \/ReadMatrix cols matrix row cursor=false)->
 Eliminating rows cols original orhs matrix rhs rank cursor pivots(row+1).
Proof.
 intros[Hg[Hself Hcross]]Hkeep;split;[assumption|];split;[assumption|].
 intros other Ho Hne;destruct(Z.eq_dec other row)as[->|Hother].
 - destruct Hkeep;[congruence|assumption].
 - apply Hcross;[unfold Index in *;lia|assumption].
Qed.
Lemma matrix_ext_equivalent rows cols first frhs second srhs:
 0<=cols->(forall row col,Index rows row->Index cols col->first row col=second row col)->
 (forall row,Index rows row->frhs row=srhs row)->Equivalent rows cols first frhs second srhs.
Proof.
 intros Hcols Hmatrix Hrhs x;split;intros Hsolution row Hr.
 - rewrite<-Hrhs by assumption;rewrite<-Hsolution by assumption;unfold Dot;apply dot_ext.
   intros col Hcol;symmetry;apply Hmatrix;[assumption|unfold Index;rewrite Z2Nat.id in Hcol by assumption;assumption].
 - rewrite Hrhs by assumption;rewrite<-Hsolution by assumption;unfold Dot;apply dot_ext.
   intros col Hcol;apply Hmatrix;[assumption|unfold Index;rewrite Z2Nat.id in Hcol by assumption;assumption].
Qed.
Theorem echelon_ext rows cols first second rank cursor pivots:
 Echelon rows cols first rank cursor pivots->
 (forall row col,Index rows row->Index cols col->first row col=second row col)->
 Echelon rows cols second rank cursor pivots.
Proof.
 intros He Hmatrix;pose proof(echelon_rank He)as Hr;pose proof(echelon_cursor He)as Hc;constructor;try assumption.
 - intros row Hrow;destruct(echelon_pivots He row Hrow)as[Hp[Hself[Hcross Hleft]]].
   split;[assumption|];split.
   + rewrite<-Hmatrix;[assumption|unfold Index in *;lia|unfold Index in *;lia].
   + split.
     * intros other Ho Hne;rewrite<-Hmatrix;[apply Hcross;assumption|assumption|unfold Index in *;lia].
     * intros col Hcol;rewrite<-Hmatrix;[apply Hleft;assumption|unfold Index in *;lia|unfold Index in *;lia].
 - intros row col Hrow Hcol;rewrite<-Hmatrix;[apply(echelon_remaining He);assumption|unfold Index in *;lia|unfold Index in *;lia].
Qed.
Definition SwapValues(values:list Z)(a b:Z):list Z:=
 replace_Znth b(Znth a values 0)(replace_Znth a(Znth b values 0)values).
Lemma swap_values_length values a b:Zlength(SwapValues values a b)=Zlength values.
Proof. unfold SwapValues;rewrite !Zlength_replace_Znth;reflexivity. Qed.
Lemma swap_values_binary values a b:Binary values->Index(Zlength values)a->Index(Zlength values)b->Binary(SwapValues values a b).
Proof.
 intros Hb Ha Hbb;unfold SwapValues;apply binary_write.
 - apply binary_write;[assumption|assumption|apply binary_at;assumption].
 - rewrite Zlength_replace_Znth;assumption.
 - apply binary_at;assumption.
Qed.
Theorem swap_values_read values a b row:
 Index(Zlength values)a->Index(Zlength values)b->Index(Zlength values)row->
 ReadVector(SwapValues values a b)row=SwapVector(ReadVector values)a b row.
Proof.
 intros Ha Hb Hrow;unfold SwapValues,ReadVector,SwapVector.
 destruct(Z.eq_dec row b)as[->|Hrb].
 - rewrite Znth_replace_Znth_Same by(rewrite Zlength_replace_Znth;assumption).
   unfold SwapIndex;destruct(Z.eqb_spec b a)as[->|Hba];[reflexivity|rewrite Z.eqb_refl;reflexivity].
 - rewrite Znth_replace_Znth_Diff by(rewrite?Zlength_replace_Znth;unfold Index in *;lia).
   destruct(Z.eq_dec row a)as[->|Hra].
   + rewrite Znth_replace_Znth_Same by assumption;rewrite swap_index_self;reflexivity.
   + rewrite Znth_replace_Znth_Diff by(unfold Index in *;lia);rewrite swap_index_other by assumption;reflexivity.
Qed.
Theorem swap_eliminating rows cols original orhs matrix rhs swapped rank cursor pivots pivot:
 Gauss rows cols original orhs matrix rhs rank cursor pivots->rank<=pivot<rows->rank<rows->cursor<cols->
 SwapProgress rows cols(ReadMatrix cols matrix)(ReadMatrix cols swapped)rank pivot cols->
 Zlength swapped=rows*cols->Binary swapped->Znth(pivot*cols+cursor)matrix 0=1->
 Eliminating rows cols original orhs swapped(SwapValues rhs rank pivot)rank cursor pivots 0.
Proof.
 intros[Hi[Heq He]]Hp Hrank Hcursorlt Hswap Hslen Hsbin Hone.
 destruct Hi as[Hrows[Hcols[Hmlen[Hrlen[Hmb Hrb]]]]].
 pose proof(echelon_cursor He)as Hcursor;pose proof(echelon_rank He)as Hrankbounds.
 assert(Ha:Index rows rank)by(unfold Index;lia).
 assert(Hb:Index rows pivot)by(unfold Index;lia).
 assert(Hnew:Gauss rows cols original orhs swapped(SwapValues rhs rank pivot)rank cursor pivots).
 { split.
   - split;[assumption|];split;[assumption|];split;[assumption|];split;[rewrite swap_values_length;assumption|];split.
     + assumption.
     + apply swap_values_binary;[assumption|rewrite Hrlen;assumption|rewrite Hrlen;assumption].
   - split.
     + eapply equivalent_trans;[exact Heq|].
       eapply equivalent_trans;[exact(swap_rows_equivalent rows cols(ReadMatrix cols matrix)(ReadVector rhs)rank pivot Ha Hb)|].
       apply matrix_ext_equivalent;[lia|intros row col Hr Hc;symmetry;apply(swap_progress_complete rows cols);assumption|].
       intros row Hr;symmetry;apply swap_values_read;rewrite Hrlen;assumption.
     + apply(echelon_ext rows cols(SwapRows(ReadMatrix cols matrix)rank pivot));[apply echelon_swap;assumption|].
       intros row col Hr Hc;symmetry;apply(swap_progress_complete rows cols);assumption. }
 split;[assumption|];split.
 - rewrite(swap_progress_complete rows cols(ReadMatrix cols matrix)(ReadMatrix cols swapped)rank pivot Hswap rank cursor).
   + unfold SwapRows;rewrite swap_index_self;unfold ReadMatrix;rewrite Hone;reflexivity.
   + assumption.
   + unfold Index in *;lia.
 - intros row Hrow;unfold Index in Hrow;lia.
Qed.

Theorem xor_vector_read values target source row:
 Binary values->Index(Zlength values)target->Index(Zlength values)source->Index(Zlength values)row->
 ReadVector(replace_Znth target(Z.lxor(Znth target values 0)(Znth source values 0))values)row=
 AddRhs(ReadVector values)target source row.
Proof.
 intros Hb Ht Hs Hr;rewrite read_vector_write by assumption.
 rewrite binary_xor by(apply binary_at;assumption);rewrite boolz_asbool.
 unfold SetBit,AddRhs;reflexivity.
Qed.
Theorem xor_vector_binary values target source:
 Binary values->Index(Zlength values)target->Index(Zlength values)source->
 Binary(replace_Znth target(Z.lxor(Znth target values 0)(Znth source values 0))values).
Proof.
 intros Hb Ht Hs;apply binary_write;[assumption|assumption|].
 rewrite binary_xor by(apply binary_at;assumption);apply boolz_binary.
Qed.
Theorem eliminating_add rows cols original orhs matrix rhs added rank cursor pivots row:
 Eliminating rows cols original orhs matrix rhs rank cursor pivots row->
 Index rows row->Index rows rank->row<>rank->cursor<cols->
 Znth(row*cols+cursor)matrix 0=1->Zlength added=rows*cols->Binary added->
 AddProgress rows cols(ReadMatrix cols matrix)(ReadMatrix cols added)row rank cursor cols->
 Eliminating rows cols original orhs added
  (replace_Znth row(Z.lxor(Znth row rhs 0)(Znth rank rhs 0))rhs)rank cursor pivots(row+1).
Proof.
 intros[[Hi[Heq He]][Hself Hcross]]Hrow Hrank Hne Hcursor Hone Halen Hab Hprogress.
 destruct Hi as[Hrows[Hcols[Hmlen[Hrlen[Hmb Hrb]]]]].
 assert(Hmatrix:forall r c,Index rows r->Index cols c->ReadMatrix cols added r c=AddRow(ReadMatrix cols matrix)row rank r c).
 { apply(add_progress_complete rows cols(ReadMatrix cols matrix)(ReadMatrix cols added)row rank cursor);[assumption|].
   intros col Hcol Hleft;apply(echelon_remaining He);[unfold Index in Hrank;lia|exact(conj(proj1 Hcol)Hleft)]. }
 assert(Hrhs:forall r,Index rows r->
   ReadVector(replace_Znth row(Z.lxor(Znth row rhs 0)(Znth rank rhs 0))rhs)r=AddRhs(ReadVector rhs)row rank r).
 { intros r Hr;apply xor_vector_read;[assumption|rewrite Hrlen;assumption|rewrite Hrlen;assumption|rewrite Hrlen;assumption]. }
 assert(Hnew:Gauss rows cols original orhs added(replace_Znth row(Z.lxor(Znth row rhs 0)(Znth rank rhs 0))rhs)rank cursor pivots).
 { split.
   - split;[assumption|];split;[assumption|];split;[assumption|];split;[rewrite Zlength_replace_Znth;assumption|];split.
     + assumption.
     + apply xor_vector_binary;[assumption|rewrite Hrlen;assumption|rewrite Hrlen;assumption].
   - split.
     + eapply equivalent_trans;[exact Heq|].
       eapply equivalent_trans;[exact(add_row_equivalent rows cols(ReadMatrix cols matrix)(ReadVector rhs)row rank Hrow Hrank Hne)|].
       apply matrix_ext_equivalent;[lia|intros r c Hr Hc;symmetry;apply Hmatrix;assumption|intros r Hr;symmetry;apply Hrhs;assumption].
     + apply(echelon_ext rows cols(AddRow(ReadMatrix cols matrix)row rank));[apply echelon_add;[assumption|exact(proj2 Hrank)]|].
       intros r c Hr Hc;symmetry;apply Hmatrix;assumption. }
 split;[assumption|];split.
 - rewrite Hmatrix;[rewrite add_row_source by assumption;assumption|assumption|unfold Index;pose proof(echelon_cursor He);lia].
 - intros other Ho Hother;rewrite Hmatrix;[|unfold Index in *;lia|unfold Index;pose proof(echelon_cursor He);lia].
   destruct(Z.eq_dec other row)as[->|Hotherrow].
   + apply add_row_pivot_zero;[unfold ReadMatrix;rewrite Hone;reflexivity|assumption].
   + rewrite add_row_other by assumption;apply Hcross;[unfold Index in *;lia|assumption].
Qed.
Theorem output_prefix_ext rows cols matrix rhs rank pivots processed first second:
 0<=cols->OutputPrefix rows cols matrix rhs rank pivots processed first->
 (forall col,Index cols col->first col=second col)->OutputPrefix rows cols matrix rhs rank pivots processed second.
Proof.
 intros Hcols[Hsupport Hsolved]Hsame;split.
 - intros col Hcol Hnot;rewrite<-Hsame by assumption;apply Hsupport;assumption.
 - intros row Hr;rewrite<-Hsolved by assumption;unfold Dot;apply dot_terms_ext.
   intros col Hcol;rewrite<-Hsame;[reflexivity|unfold Index;rewrite Z2Nat.id in Hcol by assumption;assumption].
Qed.
Theorem finished_first_pivot rows cols matrix rank cursor pivots row pivot:
 Echelon rows cols(ReadMatrix cols matrix)rank cursor pivots->(cursor=cols \/rank=rows)->
 Index rows row->Index cols pivot->RowZero cols matrix row pivot->Znth(row*cols+pivot)matrix 0=1->
 Index rank row /\pivot=pivots row.
Proof.
 intros He Hdone Hrow Hp Hleft Hone.
 assert(Hrank:Index rank row).
 { destruct(Z_lt_dec row rank);[unfold Index in *;lia|].
   pose proof(echelon_finished_zero rows cols(ReadMatrix cols matrix)rank cursor pivots row He Hdone ltac:(unfold Index in Hrow;lia)pivot Hp)as Hz.
   unfold ReadMatrix in Hz;rewrite Hone in Hz;discriminate. }
 split;[assumption|];destruct(echelon_pivots He row Hrank)as[Hpv[Hself[Hcross Hbefore]]].
 destruct(Z_lt_dec pivot(pivots row)).
 - specialize(Hbefore pivot ltac:(unfold Index in Hp;lia));unfold ReadMatrix in Hbefore;rewrite Hone in Hbefore;discriminate.
 - destruct(Z_lt_dec(pivots row)pivot);[specialize(Hleft(pivots row)ltac:(unfold Index in Hpv;lia));congruence|lia].
Qed.
Theorem output_state_write rows cols original orhs matrix rhs solution rank pivots row pivot:
 OutputState rows cols original orhs matrix rhs solution rank pivots row->Index rows row->Index cols pivot->
 RowZero cols matrix row pivot->Znth(row*cols+pivot)matrix 0=1->
 OutputState rows cols original orhs matrix rhs(replace_Znth pivot(Z.land(Znth row rhs 0)1)solution)rank pivots(row+1).
Proof.
 intros[Hfinished[Hlen[Hb Houtput]]]Hrow Hp Hleft Hone;pose proof Hfinished as Hkept.
 destruct Hfinished as[cursor[[Hi[Heq He]]Hdone]].
 destruct Hi as[Hrows[Hcols[Hmlen[Hrlen[Hmb Hrb]]]]].
 destruct(finished_first_pivot rows cols matrix rank cursor pivots row pivot He Hdone Hrow Hp Hleft Hone)as[Hrank Hpivot].
 assert(Hvalue:BinaryValue(Znth row rhs 0))by(apply binary_at;[assumption|unfold Index in Hrow;lia]).
 rewrite binary_land_one by assumption;split.
 - exact Hkept.
 - split;[rewrite Zlength_replace_Znth;assumption|];split.
   + apply binary_write;[assumption|rewrite Hlen;assumption|assumption].
   + eapply output_prefix_ext;[lia|exact(output_pivot_step rows cols(ReadMatrix cols matrix)(ReadVector rhs)rank cursor pivots row(ReadVector solution)He Hrank Houtput)|].
     intros col Hcol;rewrite read_vector_write by(rewrite Hlen;assumption).
     rewrite Hpivot;reflexivity.
Qed.
Theorem output_state_zero rows cols original orhs matrix rhs solution rank pivots row:
 OutputState rows cols original orhs matrix rhs solution rank pivots row->Index rows row->
 RowZero cols matrix row cols->Z.land(Znth row rhs 0)1=0->
 OutputState rows cols original orhs matrix rhs solution rank pivots(row+1).
Proof.
 intros[Hfinished[Hlen[Hb Houtput]]]Hrow Hzero Hrhs;split;[assumption|];split;[assumption|];split;[assumption|].
 destruct Hfinished as[cursor[[Hi[Heq He]]Hdone]].
 destruct Hi as[Hrows[Hcols[Hmlen[Hrlen[Hmb Hrb]]]]].
 apply output_zero_step;[lia|assumption|assumption|].
 unfold ReadVector;apply binary_land_zero;[assumption|unfold Index in Hrow;lia|assumption].
Qed.
