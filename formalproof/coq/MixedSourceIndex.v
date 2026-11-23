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
From HybridQCP Require Import MixedLocalConfiguration.
Import ListNotations.
Set Implicit Arguments.

(* Locations are annotations. Checking uniqueness does not compare syntax
   containing functional rewrite annotations and does not alter execution. *)
Fixpoint source_loop_entries (p:mixed_statement) : list(nat*mixed_statement) :=
 match p with
 | MProgram _ | MRewrite _ _ _ _ _ => []
 | MSequence a b | MConditional _ a b => source_loop_entries a++source_loop_entries b
 | MLocal _ _ _ b => source_loop_entries b
 | MWhile loc _ _ b => (loc,b)::source_loop_entries b end.
Fixpoint lookup_loop_body loc (entries:list(nat*mixed_statement)) :=
 match entries with []=>None |(key,body)::rest=>
 if Nat.eqb loc key then Some body else lookup_loop_body loc rest end.
Definition source_body_index fallback p loc :=
 match lookup_loop_body loc(source_loop_entries p)with Some body=>body|None=>fallback end.
Fixpoint unique_locationsb (locations:list nat) := match locations with
 |[]=>true |loc::rest=>negb(existsb(Nat.eqb loc)rest) && unique_locationsb rest end.
Definition source_locationsb p := unique_locationsb(map fst(source_loop_entries p)).
Lemma unique_locationsb_sound xs : unique_locationsb xs=true ->NoDup xs.
Proof.
 induction xs as[|x xs IH]; cbn; intros H; [constructor|].
 apply andb_true_iff in H as[Absent Rest]; constructor; [|apply IH,Rest].
 intros Member; apply negb_true_iff in Absent.
 assert(existsb(Nat.eqb x)xs=true)as Present.
 { apply existsb_exists; exists x; split; [exact Member|apply Nat.eqb_refl]. }
 congruence.
Qed.
Lemma lookup_loop_body_member entries loc body :
 NoDup(map fst entries) ->In(loc,body)entries ->lookup_loop_body loc entries=Some body.
Proof.
 induction entries as[|[key value]rest IH]; cbn; intros Unique Member; [contradiction|].
 inversion Unique as[|? ? Absent Tail]; subst.
 destruct Member as[Equal|Member].
 - inversion Equal; subst; rewrite Nat.eqb_refl; reflexivity.
 - destruct(Nat.eqb loc key)eqn:Equal.
   + apply Nat.eqb_eq in Equal; subst. exfalso; apply Absent.
     change(In(fst(key,body))(map fst rest)); apply in_map,Member.
   + apply IH; assumption.
Qed.
Fixpoint source_rewrites_scoped p : Prop := match p with
 | MProgram _=>True
 | MSequence a b | MConditional _ a b=>source_rewrites_scoped a /\source_rewrites_scoped b
 | MLocal _ _ _ b | MWhile _ _ _ b=>source_rewrites_scoped b
 | MRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Lemma source_entries_indexed p : forall index,
 (forall loc body,In(loc,body)(source_loop_entries p)->index loc=body) ->
 source_rewrites_scoped p ->local_configuration_indexed index p.
Proof.
 induction p; intros index Lookup Scoped; cbn in *.
 - exact I.
 - destruct Scoped as[A B]; split; [apply IHp1|apply IHp2]; try assumption;
   intros loc body Member; apply Lookup,in_or_app; auto.
 - destruct Scoped as[A B]; split; [apply IHp1|apply IHp2]; try assumption;
   intros loc body Member; apply Lookup,in_or_app; auto.
 - apply IHp; assumption.
 - split; [apply Lookup; auto|]. apply IHp; [|exact Scoped].
   intros key body Member; apply Lookup; auto.
 - exact Scoped.
Qed.
Theorem computed_source_index_correct p fallback :
 source_locationsb p=true ->source_rewrites_scoped p ->
 local_configuration_indexed(source_body_index fallback p)p.
Proof.
 intros Unique Scoped; apply source_entries_indexed; [|exact Scoped].
 intros loc body Member; unfold source_body_index.
 rewrite(@lookup_loop_body_member _ loc body); [reflexivity| |exact Member].
 apply unique_locationsb_sound,Unique.
Qed.
Theorem computed_source_configuration_resources p fallback pred nl specs impl check policy locals_at kc select :
 call_address_policy_sound pred nl specs policy ->selector_scoped select ->
 source_locationsb p=true ->source_rewrites_scoped p ->
 guarded_origin_resources pred nl specs impl check
 (checked_local_configuration check policy locals_at kc select(source_body_index fallback p))p.
Proof.
 intros Policy Select Unique Scoped; apply checked_local_configuration_resources; try assumption.
 apply computed_source_index_correct; assumption.
Qed.

Theorem computed_source_verify_sound pred nl specs impl rho cert check wu cu du lu code initial f n checker w po pc
 policy locals_at kc select fallback :
 mixed_tree_interfaces pred nl cert check wu cu du lu specs impl ->checker_sound pred nl checker ->
 call_address_policy_sound pred nl specs policy ->selector_scoped select ->
 source_locationsb(mixed_source_body f)=true ->source_rewrites_scoped(mixed_source_body f) ->
 models pred nl rho initial w ->heap_wf(freeze initial) ->bounded_state n initial ->
 below n(mixed_source_function_vars specs f) ->finite_world w ->
 heap_meaning pred rho(h(freeze initial))(wmem w)po ->subperm po(wperm w) ->
 mixed_meaning pred nl rho[]w(mixed_source_require f)pc ->subperm pc(wperm w) ->disjoint pc po ->
 guarded_verify_function pred nl cert check wu cu du lu specs code
  (checked_local_configuration check policy locals_at kc select(source_body_index fallback(mixed_source_body f)))initial f n checker=true ->
 mixed_source_function_correct pred nl impl rho w f.
Proof.
 intros Interfaces Checker Policy Select Unique Scoped Model Wf Bound Vars Fin Heap Subo Pre Subc Apart Accepted.
 eapply checked_local_verify_sound; try eassumption.
 apply computed_source_index_correct; assumption.
Qed.
