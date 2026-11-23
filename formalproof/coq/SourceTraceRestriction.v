From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState Expressions ConditionalEval QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ReadSourceAssertions BoundValueReadTrace SourceValueReadTrace MemoryFrame ReadSourceWorldExtension NLFootprintSupport SeparatedSourceExit.
Import ListNotations.
Set Implicit Arguments.
Lemma bound_value_reads_restrict rho env w e value reads frame :
 bound_value_reads rho env w e value reads ->Forall(fun a=>~frame a)reads ->
 bound_value_reads rho env(world_without_permission w frame)e value reads.
Proof.
 intro Trace; induction Trace; intro Away.
 - constructor; assumption.
 - inversion Away; subst; eapply BVR_local; [exact H|split; assumption|exact H1|exact H2].
 - apply Forall_app in Away as[Before Last]; inversion Last; subst.
   eapply BVR_read; [apply IHTrace,Before|split; assumption|exact H0|exact H1].
 - constructor; apply IHTrace,Away.
 - apply Forall_app in Away as[A B]; constructor; [apply IHTrace1,A|apply IHTrace2,B].
 - apply Forall_app in Away as[A B]; eapply BVR_true; [apply IHTrace1,A|exact H|apply IHTrace2,B].
 - apply Forall_app in Away as[A B]; eapply BVR_false; [apply IHTrace1,A|apply IHTrace2,B].
Qed.
Lemma argument_value_reads_restrict rho env w es values reads frame :
 argument_value_reads rho env w es values reads ->Forall(fun a=>~frame a)reads ->
 argument_value_reads rho env(world_without_permission w frame)es values reads.
Proof.
 intro Trace; induction Trace; intro Away; [constructor|].
 apply Forall_app in Away as[A B]; constructor.
 - eapply bound_value_reads_restrict; eassumption.
 - apply IHTrace,B.
Qed.
Theorem source_value_trace_restrict f :forall pred nl demand rho env w p reads frame,
 predicates_local pred ->nl_demand_sound nl demand ->
 source_value_trace pred(supported_nl nl demand(wperm(world_without_permission w frame)))rho env w f p reads ->
 Forall(fun a=>~frame a)reads ->
 source_value_trace pred nl rho env(world_without_permission w frame)f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl demand rho env w p reads frame Local Demand Trace Away; cbn in Trace|-*.
 - destruct Trace as[values[Eval Atom]]; exists values; split.
   + eapply argument_value_reads_restrict; eassumption.
   + eapply read_atom_memory_frame; [exact Local|intros z Own; reflexivity|exact Atom].
 - destruct Trace as[values[head[tail[Eval[[Condition Support][Body Eq]]]]]]; subst reads.
   apply Forall_app in Away as[Head Tail]; exists values,head,tail; split.
   + eapply argument_value_reads_restrict; eassumption.
   + split.
     * apply(Demand id values w(world_without_permission w frame)); [|exact Support|intros z Member; reflexivity|exact Condition].
       eapply Forall_impl; [|exact Support]. intros z Own; exact(proj1 Own).
     * split; [eapply IH; eassumption|reflexivity].
 - destruct Trace as[pa[pb[ra[rb[D[J[A[B Eq]]]]]]]]; subst reads; apply Forall_app in Away as[AwayA AwayB].
   exists pa,pb,ra,rb; split; [exact D|]. split; [exact J|]. split; [eapply IHa; eassumption|].
   split; [eapply IHb; eassumption|reflexivity].
 - destruct Trace as[A|B]; [left; eapply IHa|right; eapply IHb]; eassumption.
 - destruct Trace as[v Body]; exists v; eapply IH; eassumption.
 - destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; subst reads; apply Forall_app in Away as[Head Tail].
   exists v,head,tail; split; [eapply bound_value_reads_restrict; eassumption|]. split; [|reflexivity].
   destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Corollary source_meaning_restricted_from_trace f pred nl demand rho env w p reads frame :
 predicates_local pred ->nl_demand_sound nl demand ->
 source_value_trace pred(supported_nl nl demand(wperm(world_without_permission w frame)))rho env w f p reads ->
 Forall(fun a=>~frame a)reads ->subperm p(wperm w) ->disjoint p frame ->
 read_source_meaning pred nl rho env(world_without_permission w frame)f p /\subperm p(wperm(world_without_permission w frame)).
Proof.
 intros Local Demand Trace Away Sub Apart; split.
 - eapply source_value_trace_erases,source_value_trace_restrict; eassumption.
 - intros z Own; split; [apply Sub,Own|exact(Apart z Own)].
Qed.
