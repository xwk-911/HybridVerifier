From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions ConditionalEval QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions BoundValueReadTrace SourceValueReadTrace MemoryFrame ReadSourceWorldExtension NLFootprintSupport SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Lemma bound_value_reads_transfer rho env w e value reads target :
 (forall a,wmem w a=wmem target a) ->wenv w=wenv target ->
 bound_value_reads rho env w e value reads ->Forall(wperm target)reads ->
 bound_value_reads rho env target e value reads.
Proof.
 intros Mem Env Trace; induction Trace; intro Away.
 - constructor; assumption.
 - inversion Away; subst; eapply BVR_local; [rewrite <-Env; exact H|assumption|exact H1|rewrite <-Mem; exact H2].
 - apply Forall_app in Away as[Before Last]; inversion Last; subst.
   eapply BVR_read; [apply IHTrace,Before|assumption|exact H0|rewrite <-Mem; exact H1].
 - constructor; apply IHTrace,Away.
 - apply Forall_app in Away as[A B]; constructor; [apply IHTrace1,A|apply IHTrace2,B].
 - apply Forall_app in Away as[A B]; eapply BVR_true; [apply IHTrace1,A|exact H|apply IHTrace2,B].
 - apply Forall_app in Away as[A B]; eapply BVR_false; [apply IHTrace1,A|apply IHTrace2,B].
Qed.
Lemma argument_value_reads_transfer rho env w es values reads target :
 (forall a,wmem w a=wmem target a) ->wenv w=wenv target ->
 argument_value_reads rho env w es values reads ->Forall(wperm target)reads ->
 argument_value_reads rho env target es values reads.
Proof.
 intros Mem Env Trace; induction Trace; intro Away; [constructor|].
 apply Forall_app in Away as[A B]; constructor.
 - eapply bound_value_reads_transfer; eassumption.
 - apply IHTrace,B.
Qed.
Theorem source_value_trace_transfer f :forall pred nl demand rho env w p reads target,
 predicates_local pred ->nl_demand_sound nl demand ->
 (forall a,wmem w a=wmem target a) ->wenv w=wenv target ->subperm(wperm target)(wperm w) ->
 source_value_trace pred(supported_nl nl demand(wperm target))rho env w f p reads ->
 Forall(wperm target)reads ->
 source_value_trace pred nl rho env target f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl demand rho env w p reads target Local Demand Mem Env Sub Trace Away; cbn in Trace|-*.
 - destruct Trace as[values[Eval Atom]]; exists values; split.
   + eapply argument_value_reads_transfer; eassumption.
   + eapply read_atom_memory_frame; [exact Local|intros z Own; apply Mem|exact Atom].
 - destruct Trace as[values[head[tail[Eval[[Condition Support][Body Eq]]]]]]; subst reads.
   apply Forall_app in Away as[Head Tail]; exists values,head,tail; split.
   + eapply argument_value_reads_transfer; eassumption.
   + split.
     * apply(Demand id values w target); [|exact Support|intros z Member; apply Mem|exact Condition].
       eapply Forall_impl; [|exact Support]. intros z Own; apply Sub,Own.
     * split; [eapply IH; eassumption|reflexivity].
 - destruct Trace as[pa[pb[ra[rb[D[J[A[B Eq]]]]]]]]; subst reads; apply Forall_app in Away as[AwayA AwayB].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|]. split; [eapply IHa; eassumption|].
   split; [eapply IHb; eassumption|reflexivity].
 - destruct Trace as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Trace as[v Body]; exists v; eapply IH; eassumption.
 - destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; subst reads; apply Forall_app in Away as[Head Tail].
   exists v,head,tail; split; [eapply bound_value_reads_transfer; eassumption|]. split; [|reflexivity].
   destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption.
Qed.
