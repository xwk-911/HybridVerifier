Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Bool.Bool Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import PVbenchAlgoVeri.AlgoVeri.unionfind_find.rocq.spec_lib.
Import ListNotations.
Local Open Scope Z_scope.
Inductive UpstreamFind (parent ranks : list Z) : Z -> Z -> Prop :=
| upstream_stop : forall i, OuterGuard parent ranks i && InnerGuard parent ranks i=false ->UpstreamFind parent ranks i i
| upstream_step : forall i result, OuterGuard parent ranks i && InnerGuard parent ranks i=true ->
 UpstreamFind parent ranks (Znth i parent 0) result ->UpstreamFind parent ranks i result.

Lemma findfuel_root fuel parent ranks root : Root parent root ->FindFuel fuel parent ranks root=root.
Proof.
 intros Hr. destruct fuel;[reflexivity|]. cbn [FindFuel]. unfold InnerGuard. rewrite Hr,Z.eqb_refl. cbn.
 rewrite andb_false_r. reflexivity.
Qed.

Lemma guards_true parent ranks i : Valid parent ranks ->0<=i<Zlength parent ->~Root parent i ->
 OuterGuard parent ranks i && InnerGuard parent ranks i=true.
Proof.
 intros [Hl Hv] Hi Hnot. pose proof (Hv i Hi) as [Hp [Hr Hinc]].
 assert (Hneq : Znth i parent 0<>i) by exact Hnot. specialize (Hinc Hneq).
 pose proof (Hv (Znth i parent 0) Hp) as [_ [Hrp _]].
 unfold OuterGuard,InnerGuard. repeat rewrite andb_true_iff.
 repeat split; try (apply Z.leb_le;lia);try (apply Z.ltb_lt;lia).
 apply Bool.negb_true_iff,Z.eqb_neq;assumption.
Qed.

Lemma representative_root parent ranks root : Root parent root ->Representative parent ranks root=root.
Proof. apply findfuel_root. Qed.

Lemma representative_child parent ranks child root : Valid parent ranks ->0<=child<Zlength parent ->
 child<>root ->Znth child parent 0=root ->Root parent root ->Representative parent ranks child=root.
Proof.
 intros Hv Hi Hneq Hchild Hr. unfold Representative.
 destruct (length parent) eqn:Hlen;[rewrite Zlength_correct,Hlen in Hi;lia|].
 cbn [FindFuel]. rewrite guards_true by (try assumption; unfold Root;lia).
 rewrite Hchild. apply findfuel_root;assumption.
Qed.

Lemma root_guard_false parent ranks i : Root parent i ->
 OuterGuard parent ranks i && InnerGuard parent ranks i=false.
Proof. intros Hr. unfold InnerGuard. rewrite Hr,Z.eqb_refl. cbn. apply andb_false_r. Qed.

Lemma findfuel_upstream fuel parent ranks : Valid parent ranks ->
 forall i,0<=i<Zlength parent ->Zlength parent-Znth i ranks 0<=Z.of_nat fuel ->
 UpstreamFind parent ranks i (FindFuel fuel parent ranks i) /\
 Root parent (FindFuel fuel parent ranks i) /\0<=FindFuel fuel parent ranks i<Zlength parent.
Proof.
 intros Hv. induction fuel as [|fuel IH];intros i Hi Hfuel.
 - pose proof (proj2 Hv i Hi) as [_ [Hr _]]. cbn in Hfuel. lia.
 - destruct (Z.eq_dec (Znth i parent 0) i) as [Hroot|Hnot].
   + change (Root parent i) in Hroot. rewrite findfuel_root by assumption.
     split;[apply upstream_stop;apply root_guard_false;assumption|auto].
   + pose proof (guards_true parent ranks i Hv Hi Hnot) as Hguard.
     pose proof (proj2 Hv i Hi) as [Hp [Hr Hinc]]. specialize(Hinc Hnot).
     assert (Hmeasure : Zlength parent-Znth (Znth i parent 0) ranks 0<=Z.of_nat fuel).
     { rewrite Nat2Z.inj_succ in Hfuel. lia. }
     pose proof (IH (Znth i parent 0) Hp Hmeasure) as [Hfind [Hresroot Hresrange]].
     cbn [FindFuel]. rewrite Hguard. split;[apply upstream_step;assumption|auto].
Qed.

Lemma upstream_find_unique parent ranks i a : UpstreamFind parent ranks i a ->
 forall b,UpstreamFind parent ranks i b ->a=b.
Proof.
 intros Hfind. induction Hfind;intros b Hb;inversion Hb;subst;try congruence.
 apply IHHfind;assumption.
Qed.

Lemma representative_upstream parent ranks i : Valid parent ranks ->0<=i<Zlength parent ->
 UpstreamFind parent ranks i (Representative parent ranks i) /\
 Root parent (Representative parent ranks i) /\0<=Representative parent ranks i<Zlength parent.
Proof.
 intros Hv Hi. apply findfuel_upstream;[assumption|assumption|].
 pose proof (proj2 Hv i Hi) as [_ [Hr _]]. rewrite <-Zlength_correct. lia.
Qed.

Lemma valid_redirect parent ranks loser winner : Valid parent ranks ->
 0<=loser<Zlength parent ->0<=winner<Zlength parent ->loser<>winner ->
 Znth loser ranks 0<Znth winner ranks 0 ->
 Valid (replace_Znth loser winner parent) ranks.
Proof.
 intros [Hl Hv] Hlo Hwi Hneq Hless. split;[rewrite Zlength_replace_Znth;assumption|].
 intros k Hk. rewrite Zlength_replace_Znth in Hk |- *.
 destruct (Z.eq_dec k loser) as [Heq|Hkneq].
 - subst k. rewrite Znth_replace_Znth_Same by assumption. split;[assumption|]. split.
   + pose proof (Hv loser Hlo) as [_ [Hr _]]. assumption.
   + intros H;assumption.
 - rewrite Znth_replace_Znth_Diff by lia. apply Hv;assumption.
Qed.

Lemma representative_step parent ranks i : Valid parent ranks ->0<=i<Zlength parent ->~Root parent i ->
 Representative parent ranks (Znth i parent 0)=Representative parent ranks i.
Proof.
 intros Hv Hi Hnonroot. pose proof(proj2 Hv i Hi) as [Hp _].
 pose proof(proj1(representative_upstream parent ranks i Hv Hi)) as Hfind.
 pose proof(proj1(representative_upstream parent ranks (Znth i parent 0) Hv Hp)) as Hnext.
 symmetry. apply (upstream_find_unique parent ranks i _ Hfind).
 apply upstream_step;[apply guards_true;assumption|assumption].
Qed.
Lemma upstream_rank parent ranks i result : Valid parent ranks ->UpstreamFind parent ranks i result ->
 0<=i<Zlength parent ->Znth i ranks 0<=Znth result ranks 0 /\
 (i<>result ->Znth i ranks 0<Znth result ranks 0).
Proof.
 intros Hv Hfind. induction Hfind;intros Hi.
 - split;[lia|intros Hneq;lia].
 - pose proof(proj2 Hv i Hi) as [Hp [Hri Hinc]].
   assert (Hnonroot : ~Root parent i).
   { intros Hroot. pose proof(root_guard_false parent ranks i Hroot). congruence. }
   specialize(Hinc Hnonroot). specialize(IHHfind Hp). lia.
Qed.
Lemma representative_rank parent ranks i : Valid parent ranks ->0<=i<Zlength parent ->
 Znth i ranks 0<=Znth (Representative parent ranks i) ranks 0 /\
 (i<>Representative parent ranks i ->Znth i ranks 0<Znth (Representative parent ranks i) ranks 0).
Proof.
 intros Hv Hi. apply (upstream_rank parent ranks i (Representative parent ranks i));[assumption|exact(proj1(representative_upstream parent ranks i Hv Hi))|assumption].
Qed.
Lemma redirect_eval parent ranks index root : Valid parent ranks ->
 0<=index<Zlength parent ->0<=root<Zlength parent ->index<>root ->~Root parent index ->
 Root parent root ->Representative parent ranks index=root ->
 Valid (replace_Znth index root parent) ranks ->
 forall i result,UpstreamFind parent ranks i result ->0<=i<Zlength parent ->
 UpstreamFind (replace_Znth index root parent) ranks i result.
Proof.
 intros Hv Hindex Hroot Hneq Hnonroot Hrootval Hrepresentative Hnew i result Hfind.
 assert (Hnewroot : Root (replace_Znth index root parent) root).
 { unfold Root in *. rewrite Znth_replace_Znth_Diff by lia. assumption. }
 induction Hfind;intros Hi.
 - assert (Hstoproot : Root parent i).
   { destruct(Z.eq_dec (Znth i parent 0) i) as [Heq|Hne];[exact Heq|].
     pose proof(guards_true parent ranks i Hv Hi Hne). congruence. }
   assert (Hine : i<>index) by (intros Heq;subst i;contradiction).
   apply upstream_stop,root_guard_false. unfold Root in *.
   rewrite Znth_replace_Znth_Diff by lia. assumption.
 - destruct(Z.eq_dec i index) as [Heq|Hine].
   + subst i. assert (Hresult : result=root).
     { rewrite <-Hrepresentative. symmetry.
       apply (upstream_find_unique parent ranks index _ (proj1(representative_upstream parent ranks index Hv Hindex))).
       apply upstream_step with (result:=result);assumption. }
     subst result. apply upstream_step with (result:=root).
     * apply guards_true;[assumption|rewrite Zlength_replace_Znth;assumption|].
       unfold Root. rewrite Znth_replace_Znth_Same by assumption. lia.
     * rewrite Znth_replace_Znth_Same by assumption. apply upstream_stop,root_guard_false;assumption.
   + apply upstream_step with (result:=result).
     * apply guards_true;[assumption|rewrite Zlength_replace_Znth;assumption|].
       unfold Root. rewrite Znth_replace_Znth_Diff by lia. intros Hr.
       pose proof(root_guard_false parent ranks i Hr). congruence.
     * rewrite Znth_replace_Znth_Diff by lia. apply IHHfind.
       apply (proj1 (proj2 Hv i Hi)).
Qed.
Lemma compress_stable parent ranks index root : Valid parent ranks ->
 0<=index<Zlength parent ->0<=root<Zlength parent ->~Root parent index ->
 Root parent root ->Representative parent ranks index=root ->
 Valid (replace_Znth index root parent) ranks /\
 Stable parent (replace_Znth index root parent) ranks /\Root (replace_Znth index root parent) root.
Proof.
 intros Hv Hi Hr Hnonroot Hroot Hrep.
 assert (Hneq : index<>root) by (intros Heq;subst index;contradiction).
 pose proof(proj2(representative_rank parent ranks index Hv Hi) ltac:(lia)) as Hrank.
 rewrite Hrep in Hrank.
 pose proof(valid_redirect parent ranks index root Hv Hi Hr Hneq Hrank) as Hvalid.
 split;[assumption|]. split.
 - intros j Hj. pose proof(proj1(representative_upstream parent ranks j Hv Hj)) as Hfind.
   pose proof(redirect_eval parent ranks index root Hv Hi Hr Hneq Hnonroot Hroot Hrep Hvalid _ _ Hfind Hj) as Hnew.
   apply (upstream_find_unique _ _ j _ (proj1(representative_upstream _ _ j Hvalid ltac:(rewrite Zlength_replace_Znth;assumption)))).
   assumption.
 - unfold Root in *. rewrite Znth_replace_Znth_Diff by lia. assumption.
Qed.
Lemma stable_initial parent ranks : Stable parent parent ranks.
Proof. intros j Hj;reflexivity. Qed.
Lemma stable_trans parent middle final ranks : Zlength middle=Zlength parent ->
 Stable parent middle ranks ->Stable middle final ranks ->Stable parent final ranks.
Proof. intros Hl Hfirst Hsecond j Hj. rewrite Hsecond by lia. apply Hfirst;assumption. Qed.
