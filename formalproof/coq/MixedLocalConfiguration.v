From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS Expressions ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedSupport ProductionBinders MemoryFrame TemplateCall SourceCall ProgramExec
  HybridContracts HybridProgram HybridTemplateCall HybridEffects Havoc HavocExit LoopAfter TracedLoopExit
  DeclarationCPS FiniteExecution ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes
  StructuredProgram StructuredLoop StructuredEffects StructuredFrames StructuredPrefixAnalysis
  EffectAnalysis FootprintFrames StructuredAnalysis StructuredFootprints StructuredExitAnalysis ResidualLayout MixedAssertions MixedConsumeTagged MixedContractKinds MixedTemplateCall MixedProgram MixedTree
  MixedTreeSoundness MixedLoopRules MixedLoopPrefixes MixedLoopLayout MixedTreeEffects MixedPrefixEffects
  MixedTreeAnalysis MixedTreeFootprints MixedTreeExitAnalysis MixedFrameVCSeparation MixedPrefixSeparation RetainedHeap RetainedLoopExit MixedAnalysisAgreement MixedCacheOrigin.
From HybridQCP Require Import MixedGuardedExit MixedGuardedEvidence.
From HybridQCP Require Import CallArguments MixedEffectAnalysis MixedGuardedOrigin MixedGuardedComposition MixedGuardedVerify MixedVerify ResourceFilter ResourceRewrite.
Import ListNotations.
Set Implicit Arguments.

(* A local declaration interface: an accepted address is protected by the
   actual selected contract kind. This says nothing about loop execution. *)
Definition call_address_policy := nat->list cexpr->term->bool.
Definition call_address_policy_sound pred nl specs(policy:call_address_policy) :=
 forall fn args address,policy fn args address=true ->forall rho values before consumed kind,
 arguments_evaluate rho before args values ->
 subperm consumed(wperm before) ->mixed_kind_meaning pred nl rho values before(mrequires(specs fn))kind consumed ->
 wperm before(denote rho address) ->
 event_preserves(Called kind consumed(mprivate(specs fn)values before))(denote rho address).
Definition hints_protectb(policy:call_address_policy) hints address :=
 forallb(fun hint=>match hint with CallSite fn args=>policy fn args address|_=>true end)hints.
Fixpoint tree_protectb(policy:call_address_policy) body address := match body with
 | MProgram p=>hints_protectb policy(effect_hints p)address
 | MSequence a b|MConditional _ a b=>tree_protectb policy a address && tree_protectb policy b address
 | MLocal _ _ _ body|MWhile _ _ _ body=>tree_protectb policy body address
 | MRewrite _ _ _ _ _=>true end.
Lemma hints_protectb_sound pred nl specs policy rho env hints address :
 call_address_policy_sound pred nl specs policy ->hints_protectb policy hints address=true ->
 mixed_owned_calls_protect pred nl specs rho env hints(denote rho address).
Proof.
 intros Sound Checked fn args values before consumed kind Site Env Args Sub Pre Own.
 unfold hints_protectb in Checked; apply forallb_forall with(x:=CallSite fn args)in Checked; [|exact Site].
 eapply Sound; eassumption.
Qed.
Lemma tree_protectb_sound body : forall pred nl specs policy rho env address,
 call_address_policy_sound pred nl specs policy ->tree_protectb policy body address=true ->
 mixed_tree_call_protection pred nl specs rho env(denote rho address)body.
Proof.
 induction body; intros pred nl specs policy rho env address Sound Checked; cbn in Checked|-*.
 - eapply hints_protectb_sound; eassumption.
 - apply andb_true_iff in Checked as[A B]; split;
   [exact(IHbody1 pred nl specs policy rho env address Sound A)|exact(IHbody2 pred nl specs policy rho env address Sound B)].
 - apply andb_true_iff in Checked as[A B]; split;
   [exact(IHbody1 pred nl specs policy rho env address Sound A)|exact(IHbody2 pred nl specs policy rho env address Sound B)].
 - intros b Away; eapply IHbody; eassumption.
 - eapply IHbody; eassumption.
 - exact I.
Qed.
Definition local_slotb check s locals address := existsb(fun x=>match get_local x(gamma(freeze s))with
 |Some a=>check(pi(freeze s))(sprop_eq address a)|None=>false end)locals.
Definition checked_local_keep check policy s locals body r := match r with
 |Storage c=>local_slotb check s locals(address c) && tree_protectb policy body(address c)
 |Predicate _ _=>false end.
Lemma checked_local_slot_is_own_storage pred nl rho check policy s w locals body c :
 symcheck_sound check ->models pred nl rho s w ->
 checked_local_keep check policy s locals body(Storage c)=true ->
 exists x,In x locals /\wenv w x=Some(denote rho(address c)).
Proof.
 intros Sound Model Kept; apply andb_true_iff in Kept as[Slot Calls].
 apply existsb_exists in Slot as[x[Member Slot]].
 destruct(get_local x(gamma(freeze s)))as[a|]eqn:Local; [|discriminate].
 exists x; split; [exact Member|].
 destruct Model as[Heap[Opt[Env[Path NL]]]].
 pose proof(Sound _ _ Slot rho Path)as Equal.
 rewrite Equal; eapply get_local_sound; eassumption.
Qed.
Lemma checked_local_heap_analyzed hs : forall pred nl specs rho env check policy s locals body m p,
 call_address_policy_sound pred nl specs policy ->
 Forall(fun r=>checked_local_keep check policy s locals body r=true)hs ->heap_meaning pred rho hs m p ->
 mixed_tree_analyzed_heap pred nl specs rho env body hs m p.
Proof.
 induction hs as[|r hs IH]; intros pred nl specs rho env check policy s locals body m p Sound Kept Heap; [exact Heap|].
 inversion Kept as[|? ? Kr Kh]; subst; destruct Heap as[pr[ph[D[J[R H]]]]].
 exists pr,ph; split; [exact D|]. split; [exact J|]. split.
 - split; [exact R|]. destruct r as[c|id args]; [|discriminate].
   apply andb_true_iff in Kr as[Slot Calls]; split; [|exact I].
   intros a Own; assert(a=denote rho(address c))as->.
   { destruct c as[addr T[v|]]; cbn in R|-*; destruct R as[N[V Foot]]; apply Foot,Own. }
   eapply tree_protectb_sound; eassumption.
 - eapply IH; eassumption.
Qed.
Definition checked_local_configuration check policy locals_at kc select(body_at:nat->mixed_statement) : loop_configuration :=
 fun loc s=>LoopConfig(checked_local_keep check policy s(locals_at loc)(body_at loc))(kc loc s)
 (select_havoc check s(mixed_tree_write_hints(body_at loc)))select.
Theorem checked_local_configuration_certificate pred nl specs rho check policy locals_at kc select body_at loc body s w :
 call_address_policy_sound pred nl specs policy ->selector_scoped select ->body_at loc=body ->models pred nl rho s w ->
 guarded_origin_certificate pred nl specs check(checked_local_configuration check policy locals_at kc select body_at) rho s w loc body.
Proof.
 intros Sound Select Indexed Model; constructor; [exact Select|cbn; rewrite Indexed; reflexivity|].
 destruct Model as[[p[Sub Heap]]Rest].
 destruct(@filter_heap_subperm pred rho(checked_local_keep check policy s(locals_at loc)(body_at loc))
   (h(freeze s))(wmem w)p Heap)as[q[Sq Hq]].
 exists q; split; [intros a H; apply Sub,Sq,H|]. cbn.
 rewrite Indexed in Hq|-*.
 eapply(@checked_local_heap_analyzed _ pred nl specs rho(wenv w)check policy s(locals_at loc)body(wmem w)q);
   [exact Sound| |exact Hq].
 apply Forall_forall; intros r Member; apply filter_In in Member; tauto.
Qed.

(* A source-location index is checked against every actual while node.
   Rewrite annotations retain their existing scope requirements. *)
Fixpoint local_configuration_indexed(body_at:nat->mixed_statement)p : Prop := match p with
 |MProgram _=>True
 |MSequence a b|MConditional _ a b=>local_configuration_indexed body_at a /\local_configuration_indexed body_at b
 |MLocal _ _ _ body=>local_configuration_indexed body_at body
 |MWhile loc _ _ body=>body_at loc=body /\local_configuration_indexed body_at body
 |MRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Theorem checked_local_configuration_resources p : forall pred nl specs impl check policy locals_at kc select body_at,
 call_address_policy_sound pred nl specs policy ->selector_scoped select ->local_configuration_indexed body_at p ->
 guarded_origin_resources pred nl specs impl check(checked_local_configuration check policy locals_at kc select body_at)p.
Proof.
 induction p as[p|a IHp1 b IHp2|g a IHp1 b IHp2|loc x T body IHp|loc inv g body IHp|loc lhs rhs rewrite_select upd];
 intros pred nl specs impl check policy locals_at kc select body_at Sound Select Indexed; cbn in Indexed|-*.
 - exact I.
 - destruct Indexed as[A B]; split; [eapply IHp1|eapply IHp2]; eassumption.
 - destruct Indexed as[A B]; split; [eapply IHp1|eapply IHp2]; eassumption.
 - eapply IHp; eassumption.
 - destruct Indexed as[At Body]; split; [eapply IHp; eassumption|].
   intros s w rho n Model Wf Bound Vars Fin; eapply checked_local_configuration_certificate; eassumption.
 - exact Indexed.
Qed.

Theorem checked_local_verify_sound pred nl specs impl rho cert check wu cu du lu code initial f n checker w po pc
 policy locals_at kc select body_at :
 mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->checker_sound pred nl checker ->
 call_address_policy_sound pred nl specs policy ->selector_scoped select ->
 local_configuration_indexed body_at(mixed_source_body f) ->
 models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(mixed_source_function_vars specs f) ->finite_world w ->
 heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 mixed_meaning pred nl rho[]w(mixed_source_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 guarded_verify_function pred nl cert check wu cu du lu specs code
  (checked_local_configuration check policy locals_at kc select body_at)initial f n checker=true ->
 mixed_source_function_correct pred nl impl rho w f.
Proof.
 intros Interfaces Checker Policy Select Indexed Model Wf Bound Vars Fin Heap Subo Pre Subc Apart Accepted.
 eapply guarded_verify_function_sound; try eassumption.
 eapply checked_local_configuration_resources; eassumption.
Qed.
