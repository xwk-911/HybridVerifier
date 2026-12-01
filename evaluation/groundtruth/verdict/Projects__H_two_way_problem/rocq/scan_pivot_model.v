(* A strictly better comparison pivot dominates every previous candidate. *)
From PVbench.Projects.H_two_way_problem.rocq Require Import native_support scan_model factor_model.
Import ListNotations naive_C_Rules.
Local Open Scope Z_scope.
Lemma lex_pivot_wins word direction old fresh prefix:
 0<=old<fresh->0<=prefix->fresh+prefix<Zlength word->
 (forall j,0<=j<prefix->Znth(old+j)word 0=Znth(fresh+j)word 0)->
 direction*Znth(fresh+prefix)word 0>direction*Znth(old+prefix)word 0->
 (forall other,0<=other<fresh->WeakLexGe word direction old other(fresh+prefix))->
 forall other,0<=other<fresh->LexGe word direction fresh other.
Proof.
 intros Hstarts Hprefix Hroom Hsame Hbetter Hweak other Hother.
 assert(Hprevious:forall q,0<=q<=prefix->
  (forall j,0<=j<q->Znth(fresh+j)word 0=Znth(other+j)word 0)->
  direction*Znth(old+q)word 0>=direction*Znth(other+q)word 0).
 { intros q Hq Hequal;apply(Hweak other Hother q);[lia|].
   intros j Hbound;rewrite Hsame by lia;apply Hequal;lia. }
 split.
 - intros q Hq Hequal;destruct(Z_lt_ge_dec q prefix)as[Hbefore|Hafter].
   + rewrite <-Hsame by lia;apply Hprevious;[lia|exact Hequal].
   + destruct(Z.eq_dec q prefix)as[Heq|Hgreater].
     * subst q;pose proof(Hprevious prefix ltac:(lia)Hequal);lia.
     * assert(Heq:Znth(fresh+prefix)word 0=Znth(other+prefix)word 0)by(apply Hequal;lia).
       assert(Hupto:forall j,0<=j<prefix->Znth(fresh+j)word 0=Znth(other+j)word 0)by(intros;apply Hequal;lia).
       pose proof(Hprevious prefix ltac:(lia)Hupto);rewrite <-Heq in H;lia.
 - intros Hall;exfalso.
   assert(Hq:0<=prefix<Z.min(Zlength word-fresh)(Zlength word-other))by(split;[lia|apply Z.min_glb_lt;lia]).
   assert(Heq:Znth(fresh+prefix)word 0=Znth(other+prefix)word 0)by(apply Hall;exact Hq).
   assert(Hupto:forall j,0<=j<prefix->Znth(fresh+j)word 0=Znth(other+j)word 0)by(intros;apply Hall;split;[lia|apply Z.min_glb_lt;lia]).
   pose proof(Hprevious prefix ltac:(lia)Hupto);rewrite <-Heq in H;lia.
Qed.
Print Assumptions lex_pivot_wins.
Lemma weak_lex_restrict word direction start other shorter longer:
 shorter<=longer->WeakLexGe word direction start other longer->WeakLexGe word direction start other shorter.
Proof. intros Hstop Hweak q Hq Hequal;apply Hweak;[lia|exact Hequal]. Qed.
Lemma scan_pivot_change word direction len ip jp k p:
 Scan word direction len ip jp k p->len<=4294967295->jp+k<len->
 direction*Znth(jp+k)word 0>direction*Znth(Idx ip+k)word 0->
 Scan word direction len jp(jp+1)1 1.
Proof.
 intros Hscan Hmax Hloop Hbetter.
 destruct Hscan as[Hrange[Hidx[Hj[Hk[Hstop[Hp[Hlen[Hmod[Hmatch[Hperiod[Hminimal[Hweak Hearlier]]]]]]]]]]]].
 assert(Hidxfresh:Idx jp=jp).
 { unfold Idx;destruct(Z.eqb_spec jp 4294967295);[lia|reflexivity]. }
 assert(Hcutfresh:Cut jp=jp+1)by(unfold Cut;rewrite Hidxfresh;reflexivity).
 assert(Hdominates:forall other,0<=other<jp+1->LexGe word direction(jp+1)other).
 { apply(lex_pivot_wins word direction(Cut ip)(jp+1)(k-1));try(unfold Cut in*;lia).
   - intros j Hbound;replace(Cut ip+j)with(Idx ip+(j+1))by(unfold Cut;lia).
     replace(jp+1+j)with(jp+(j+1))by lia;apply Hmatch;lia.
   - replace(jp+1+(k-1))with(jp+k)by lia;replace(Cut ip+(k-1))with(Idx ip+k)by(unfold Cut;lia);exact Hbetter.
   - replace(jp+1+(k-1))with(jp+k)by lia;intros other Hother;apply Hweak;lia. }
 unfold Scan;rewrite Hidxfresh,Hcutfresh.
 split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[lia|];split;[exact Hlen|].
 split;[apply Z.mod_1_r|].
 split;[intros j Hbound;lia|].
 split;[intros j Hbound;lia|].
 split;[intros q Hq;lia|].
 split.
 - intros other Hother;destruct(Z_lt_ge_dec other(jp+1))as[Hbefore|Hafter].
   + destruct(Hdominates other ltac:(lia))as[Hfull Htie];eapply weak_lex_restrict with(longer:=Zlength word);[lia|exact Hfull].
   + assert(other=jp+1)by lia;subst other;apply weak_lex_reflexive.
 - exact Hdominates.
Qed.
Print Assumptions weak_lex_restrict.
Print Assumptions scan_pivot_change.
