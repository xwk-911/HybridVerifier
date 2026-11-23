From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState MemoryFrame ReturnCall TemplateCall NLFootprintSupport RestrictedWorldSteps ProjectedCallRelation.
Import ListNotations.
Set Implicit Arguments.
Definition nl_atoms_supported demand rho w atoms :=
 Forall(fun atom=>Forall(wperm w)(demand(nl_id atom)(terms_denote rho(nl_args atom))))atoms.
Lemma related_holds_full frame small full F :frame_restricted_world frame small full ->assertion_local F ->holds_in F small ->holds_in F full.
Proof.
 intros Rel Local[p[Sub Meaning]]; exists p; split.
 - intros a Own; exact(proj1(proj1(restricted_permissions Rel a)(Sub a Own))).
 - eapply Local; [intros a Own; exact(restricted_memory Rel a)|exact Meaning].
Qed.
Lemma related_symbolic_model_full frame small full pred rho s :predicates_local pred ->frame_restricted_world frame small full ->
 symbolic_models pred rho s small ->symbolic_models pred rho s full.
Proof.
 intros Local Rel[Heap[Opt[Env Path]]]; split.
 - eapply related_holds_full; [exact Rel|apply heap_local,Local|exact Heap].
 - split.
   + apply Forall_forall; intros resource Member; apply Forall_forall with(x:=resource)in Opt; [|exact Member].
     eapply related_holds_full; [exact Rel|apply resource_local,Local|exact Opt].
   + split; [rewrite <-(restricted_environment Rel); exact Env|exact Path].
Qed.
Lemma related_nl_support_full frame small full demand rho atoms :frame_restricted_world frame small full ->
 nl_atoms_supported demand rho small atoms ->nl_atoms_supported demand rho full atoms.
Proof.
 intros Rel Support; eapply Forall_impl; [|exact Support]. intros atom Owned.
 eapply Forall_impl; [|exact Owned]. intros a Own; exact(proj1(proj1(restricted_permissions Rel a)Own)).
Qed.
Lemma supported_nl_atoms_transfer nl demand rho w target atoms :nl_demand_sound nl demand ->
 (forall a,wmem w a=wmem target a) ->nl_atoms_supported demand rho w atoms ->nl_atoms_supported demand rho target atoms ->
 Forall(fun atom=>nl_holds nl rho atom w)atoms ->Forall(fun atom=>nl_holds nl rho atom target)atoms.
Proof.
 intros Demand Mem Old New Truth; apply Forall_forall; intros atom Member.
 apply Forall_forall with(x:=atom)in Old; [|exact Member].
 apply Forall_forall with(x:=atom)in New; [|exact Member].
 apply Forall_forall with(x:=atom)in Truth; [|exact Member].
 apply(Demand(nl_id atom)(terms_denote rho(nl_args atom))w target); [exact Old|exact New|intros a InDemand; apply Mem|exact Truth].
Qed.
Theorem supported_model_full frame small full pred nl demand rho s :predicates_local pred ->nl_demand_sound nl demand ->
 frame_restricted_world frame small full ->models pred nl rho s small ->nl_atoms_supported demand rho small(eta(freeze s)) ->
 models pred nl rho s full.
Proof.
 intros Local Demand Rel[Heap[Opt[Env[Path NL]]]]Support.
 assert(symbolic_models pred rho(freeze s)full)as[HeapFull[OptFull[EnvFull PathFull]]].
 { eapply related_symbolic_model_full; [exact Local|exact Rel|]. split; [exact Heap|]. split; [exact Opt|]. split; assumption. }
 split; [exact HeapFull|]. split; [exact OptFull|]. split; [exact EnvFull|]. split; [exact PathFull|].
 eapply supported_nl_atoms_transfer; [exact Demand|exact(restricted_memory Rel)|exact Support| |exact NL].
 eapply related_nl_support_full; eassumption.
Qed.
Theorem projected_call_updater_case pred nl demand impl upd frame code before event out rho small middle written :
 predicates_local pred ->nl_demand_sound nl demand ->call_updater_sound pred nl(interpreted_call impl)upd ->
 models pred nl rho before small ->nl_atoms_supported demand rho small(eta(freeze before)) ->
 interpreted_call(frame_projected_returns frame impl)rho event small middle ->
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))written ->
 symbolic_models pred rho(freeze out)written ->nl_atoms_supported demand rho written(upd code before event out) ->
 Forall(fun atom=>nl_holds nl rho atom written)(upd code before event out).
Proof.
 intros Local Demand Update Before BeforeSupport Call Write After Support.
 destruct Call as[full[returned[BeforeRel[Actual ReturnRel]]]].
 assert(models pred nl rho before full)as FullBefore by(eapply supported_model_full; eassumption).
 inversion Write; subst written.
 assert(concrete_write returned(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))
 (written_world returned(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))))as FullWrite.
 { econstructor.
   - exact(proj1(proj1(restricted_permissions ReturnRel _ )H)).
   - exact H0.
   - rewrite <-(restricted_memory ReturnRel); exact H1. }
 destruct(@restricted_write_step frame middle returned(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))
 (written_world returned(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event)))ReturnRel H FullWrite)
 as[small_after[SmallWrite WrittenRel]].
 inversion SmallWrite; subst small_after.
 assert(symbolic_models pred rho(freeze out)(written_world returned(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))))as FullAfter
 by(eapply related_symbolic_model_full; eassumption).
 pose proof(Update code before event out rho full returned _ FullBefore Actual FullWrite FullAfter)as FullTruth.
 eapply supported_nl_atoms_transfer; [exact Demand| | |exact Support|exact FullTruth].
 - intro address; symmetry; exact(restricted_memory WrittenRel address).
 - eapply related_nl_support_full; eassumption.
Qed.
