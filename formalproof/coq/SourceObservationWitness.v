From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadSourceAssertions BoundValueReadTrace SourceValueReadTrace
 MemoryFrame ReadSourceWorldExtension NLFootprintSupport SourceTraceWorldTransfer RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Lemma argument_value_trace_owned rho env w es values reads :argument_value_reads rho env w es values reads ->Forall(wperm w)reads.
Proof.
 intro Trace; induction Trace; [constructor|]. apply Forall_app; split; [eapply bound_value_reads_owned; exact H|exact IHTrace].
Qed.
Theorem source_value_trace_owned f :forall pred nl rho env w p reads,
 source_value_trace pred nl rho env w f p reads ->Forall(wperm w)reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb]; intros pred nl rho env w p reads Trace; cbn in Trace.
 - destruct Trace as[values[Eval Atom]]; eapply argument_value_trace_owned; exact Eval.
 - destruct Trace as[values[head[tail[Eval[Condition[Body Eq]]]]]]; subst reads; apply Forall_app; split.
   + eapply argument_value_trace_owned; exact Eval.
   + eapply IH; exact Body.
 - destruct Trace as[pa[pb[ra[rb[D[J[A[B Eq]]]]]]]]; subst reads; apply Forall_app; split; [eapply IHa|eapply IHb]; eassumption.
 - destruct Trace as[A|B]; [eapply IHa|eapply IHb]; eassumption.
 - destruct Trace as[v Body]; eapply IH; eassumption.
 - destruct Trace as[v[head[tail[Eval[Body Eq]]]]]; subst reads; apply Forall_app; split.
   + eapply bound_value_reads_owned; exact Eval.
   + destruct(Nat.eqb v 0); [eapply IHb|eapply IHa]; eassumption.
Qed.
Theorem source_value_trace_world_map f :forall pred nl nl_target rho env w p reads target,
 predicates_local pred ->(forall id values,nl id values w ->nl_target id values target) ->
 (forall a,wmem w a=wmem target a) ->wenv w=wenv target ->
 source_value_trace pred nl rho env w f p reads ->
 Forall(wperm target)reads ->
 source_value_trace pred nl_target rho env target f p reads.
Proof.
 induction f as[k args|id args body IH|a IHa b IHb|a IHa b IHb|body IH|g a IHa b IHb];
 intros pred nl nl_target rho env w p reads target Local MapNL Mem Env Trace Away; cbn in Trace|-*.
 - destruct Trace as[values[Eval Atom]]; exists values; split.
   + eapply argument_value_reads_transfer; eassumption.
   + eapply read_atom_memory_frame; [exact Local|intros z Own; apply Mem|exact Atom].
 - destruct Trace as[values[head[tail[Eval[Condition[Body Eq]]]]]]; subst reads.
   apply Forall_app in Away as[Head Tail]; exists values,head,tail; split.
   + eapply argument_value_reads_transfer; eassumption.
   + split.
     * apply MapNL,Condition.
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
Theorem supported_trace_expands f pred nl demand rho env small full p reads frame :
 predicates_local pred ->nl_demand_sound nl demand ->frame_restricted_world frame small full ->
 source_value_trace pred(supported_nl nl demand(wperm small))rho env small f p reads ->
 source_value_trace pred(supported_nl nl demand(wperm small))rho env full f p reads.
Proof.
 intros Local Demand Rel Trace; eapply source_value_trace_world_map; [exact Local| |exact(restricted_memory Rel)|exact(restricted_environment Rel)|exact Trace|].
 - intros id values[Condition Support]; split; [|exact Support].
   apply(Demand id values small full); [exact Support| |intros a Member; exact(restricted_memory Rel a)|exact Condition].
   eapply Forall_impl; [|exact Support]. intros a Own; exact(proj1(proj1(restricted_permissions Rel a)Own)).
 - eapply Forall_impl; [|eapply source_value_trace_owned; exact Trace].
   intros a Own; exact(proj1(proj1(restricted_permissions Rel a)Own)).
Qed.
Corollary supported_post_observation_witness f pred nl demand rho env small full p frame :
 predicates_local pred ->nl_demand_sound nl demand ->frame_restricted_world frame small full ->
 read_source_meaning pred(supported_nl nl demand(wperm small))rho env small f p ->
 exists reads,source_value_trace pred(supported_nl nl demand(wperm small))rho env full f p reads /\Forall(wperm small)reads.
Proof.
 intros Local Demand Rel Meaning; destruct(@source_meaning_has_value_trace f pred (supported_nl nl demand(wperm small)) rho env small p Meaning)as[reads Trace].
 exists reads; split; [eapply supported_trace_expands; eassumption|eapply source_value_trace_owned; exact Trace].
Qed.

(* The checker witness need not be definitionally the projected return world. *)
Theorem supported_post_retargets f pred nl demand rho env witness target full p frame :
 predicates_local pred ->nl_demand_sound nl demand ->
 frame_restricted_world frame witness full ->frame_restricted_world frame target full ->
 subperm p(wperm witness) ->
 read_source_meaning pred(supported_nl nl demand(wperm witness))rho env witness f p ->
 read_source_meaning pred nl rho env target f p /\subperm p(wperm target) /\disjoint p frame.
Proof.
 intros Local Demand Witness Target Sub Meaning.
 assert(subperm(wperm witness)(wperm target))as Include.
 { intros a Own; apply(restricted_permissions Target a); apply(restricted_permissions Witness a); exact Own. }
 assert(forall a,wmem witness a=wmem target a)as Mem.
 { intro a; rewrite(restricted_memory Witness a),(restricted_memory Target a); reflexivity. }
 assert(wenv witness=wenv target)as Env.
 { rewrite(restricted_environment Witness),(restricted_environment Target); reflexivity. }
 split.
 - destruct(@source_meaning_has_value_trace f pred(supported_nl nl demand(wperm witness))rho env witness p Meaning)as[reads Trace].
   eapply source_value_trace_erases; eapply source_value_trace_world_map; [exact Local| |exact Mem|exact Env|exact Trace|].
   + intros id values[Condition Support].
     apply(Demand id values witness target); [exact Support| |intros a Member; apply Mem|exact Condition].
     eapply Forall_impl; [|exact Support]. intros a Own; apply Include,Own.
   + eapply Forall_impl; [|eapply source_value_trace_owned; exact Trace]. intros a Own; apply Include,Own.
 - split.
   + intros a Own; apply Include,Sub,Own.
   + intros a Own; exact(proj2(proj1(restricted_permissions Witness a)(Sub a Own))).
Qed.
