Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From PVbenchAlgoVeri.AlgoVeri.edmond_karp.rocq Require Import spec_lib flow_lemmas cut_lemmas augment_lemmas.
Import ListNotations.
Local Open Scope Z_scope.

Lemma vertices_member n x:0<=n->(In x(Vertices n)<->Vertex n x).
Proof.
  intro Hn;unfold Vertices;rewrite in_map_iff;split.
  - intros[i[Heq Hi]];subst x;apply in_seq in Hi;destruct Hi as[Hi0 Hi];cbn in Hi;unfold Vertex.
    assert(Hi':Z.of_nat i<n)by(apply Nat2Z.inj_lt in Hi;rewrite Z2Nat.id in Hi by lia;lia);lia.
  - intros Hx;unfold Vertex in Hx;exists(Z.to_nat x);split;[rewrite Z2Nat.id by lia;reflexivity|apply in_seq;split;[lia|apply Z2Nat.inj_lt;lia]].
Qed.
Lemma vertices_length n:0<=n->Z.of_nat(length(Vertices n))=n.
Proof. intro Hn;unfold Vertices;rewrite length_map,length_seq,Z2Nat.id by exact Hn;reflexivity. Qed.
Lemma vertices_nodup n:NoDup(Vertices n).
Proof.
  unfold Vertices;remember(seq 0(Z.to_nat n))as vertices eqn:Hv.
  assert(Hnd:NoDup vertices)by(rewrite Hv;apply seq_NoDup);clear Hv.
  induction Hnd as[|i tail Hfresh Hnd IH];cbn[map];[constructor|].
  constructor;[|exact IH].
  intros Hin;apply in_map_iff in Hin;destruct Hin as[j[Heq Hin]];apply Nat2Z.inj in Heq;subst j;contradiction.
Qed.
Lemma capacity_absent us vs cs x y:~In(x,y)(combine us vs)->Capacity us vs cs x y=0.
Proof.
  revert vs cs;induction us as[|u us IH];intros vs cs Hnot;destruct vs as[|v vs];destruct cs as[|c cs];try reflexivity.
  change((if(Z.eqb x u&&Z.eqb y v)%bool then c+Capacity us vs cs x y else Capacity us vs cs x y)=0).
  destruct((Z.eqb x u&&Z.eqb y v)%bool)eqn:Hhit.
  - apply andb_true_iff in Hhit;destruct Hhit as[Hx Hy];apply Z.eqb_eq in Hx,Hy;subst x y;exfalso;apply Hnot;simpl;auto.
  - apply IH;intros Hin;apply Hnot;simpl;auto.
Qed.
Lemma capacity_bounds us vs cs x y:
  NoDup(combine us vs)->Forall(fun c=>0<=c<=100000)cs->0<=Capacity us vs cs x y<=100000.
Proof.
  revert vs cs;induction us as[|u us IH];intros vs cs Hnd Hcaps;destruct vs as[|v vs];destruct cs as[|c cs];try(change(0<=0<=100000);lia).
  inversion Hnd as[|? ? Hfresh Htail];subst;inversion Hcaps as[|? ? Hc Hcs];subst.
  change(0<=(if(Z.eqb x u&&Z.eqb y v)%bool then c+Capacity us vs cs x y else Capacity us vs cs x y)<=100000).
  destruct((Z.eqb x u&&Z.eqb y v)%bool)eqn:Hhit.
  - apply andb_true_iff in Hhit;destruct Hhit as[Hx Hy];apply Z.eqb_eq in Hx,Hy;subst x y.
    rewrite capacity_absent by exact Hfresh;lia.
  - apply IH;assumption.
Qed.
Lemma inputs_capacity n s t us vs cs:Inputs n s t us vs cs->forall x y,0<=Capacity us vs cs x y<=100000.
Proof. intros[Hn[Hs[Ht[Hne[Huv[Huc[Hu[Hv[Hc Hnd]]]]]]]]]x y;apply capacity_bounds;assumption. Qed.
Lemma net_lower nodes cap net x y:
  Admissible nodes cap net->In x nodes->In y nodes-> -cap y x<=net x y.
Proof.
  intros[Hskew Hbound]Hx Hy;pose proof(Hbound y x Hy Hx);rewrite(Hskew x y Hx Hy);lia.
Qed.
Lemma residual_bounds nodes cap net x y bound:
  Admissible nodes cap net->In x nodes->In y nodes->
  (forall u v,In u nodes->In v nodes->0<=cap u v<=bound)->
  0<=Residual cap net x y<=2*bound.
Proof.
  intros Hadmissible Hx Hy Hcap;pose proof(net_lower _ _ _ _ _ Hadmissible Hx Hy)as Hlower.
  pose proof(proj2 Hadmissible x y Hx Hy)as Hupper;pose proof(Hcap x y Hx Hy);pose proof(Hcap y x Hy Hx).
  unfold Residual;lia.
Qed.
Lemma divergence_upper nodes cap net s bound:
  Admissible nodes cap net->In s nodes->
  (forall u v,In u nodes->In v nodes->0<=cap u v<=bound)->
  Divergence nodes net s<=Z.of_nat(length nodes)*bound.
Proof.
  intros[Hskew Hbound]Hs Hcap;unfold Divergence.
  pose proof(zsum_le nodes(net s)(cap s)(fun y Hy=>Hbound s y Hs Hy))as Hle.
  pose proof(zsum_bound nodes(cap s)bound(fun y Hy=>Hcap s y Hs Hy))as Hsize;lia.
Qed.
Lemma input_residual_bounds n s t us vs cs net x y:
  Inputs n s t us vs cs->Admissible(Vertices n)(Capacity us vs cs)net->
  Vertex n x->Vertex n y->0<=Residual(Capacity us vs cs)net x y<=200000.
Proof.
  intros Hinput Hnet Hx Hy;pose proof Hinput as[Hn Hrest].
  apply(residual_bounds _ _ _ _ _ 100000 Hnet).
  - apply vertices_member;[lia|exact Hx].
  - apply vertices_member;[lia|exact Hy].
  - intros u v Hu Hv;eapply inputs_capacity;exact Hinput.
Qed.
Lemma input_value_upper n s t us vs cs net:
  Inputs n s t us vs cs->NetFeasible(Vertices n)(Capacity us vs cs)s t net->
  Divergence(Vertices n)net s<=100000*n.
Proof.
  intros Hinput[Hskew[Hbound Hconserve]];pose proof Hinput as[Hn[Hs Hrest]].
  pose proof(divergence_upper(Vertices n)(Capacity us vs cs)net s 100000(conj Hskew Hbound)
    ltac:(apply vertices_member;[lia|exact Hs])ltac:(intros;eapply inputs_capacity;exact Hinput))as Hupper.
  rewrite vertices_length in Hupper by lia;lia.
Qed.

Print Assumptions vertices_member.
Print Assumptions vertices_length.
Print Assumptions vertices_nodup.
Print Assumptions capacity_absent.
Print Assumptions capacity_bounds.
Print Assumptions inputs_capacity.
Print Assumptions net_lower.
Print Assumptions residual_bounds.
Print Assumptions divergence_upper.
Print Assumptions input_residual_bounds.
Print Assumptions input_value_upper.
