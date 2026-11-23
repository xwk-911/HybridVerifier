From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
From HybridQCP Require Import PartitionedSourceCall ProgramExec MixedProgram AssignmentCPS SourceExec EvalWellFormed.
From HybridQCP Require Import LoopBackedge WellFormedCPS PartitionedSourceProgram.

From HybridQCP Require Import LoopBodyInterface DeclarationCPS RecursiveLoopPrefixes.
From HybridQCP Require Import TaggedSourceLoopGuard.
From HybridQCP Require Import FiniteExecution.
From HybridQCP Require Import TaggedSourceLoopBody.
From HybridQCP Require Import TaggedSourceLoopPrefixes LoopControl Havoc.
From HybridQCP Require Import TaggedSourceLoopEntry.
From HybridQCP Require Import HavocExit.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceLoopExit.
From HybridQCP Require Import TaggedSourceLoopOutcome.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTree PartitionedSourceProgram PartitionedSourceTemplateCall TaggedSourceTreeEffects TaggedSourceTreeFrames StructuredFrames StructuredEffects HybridEffects TaggedSourceLoopFrameOutcome.
From HybridQCP Require Import TaggedSourcePrefixEffects TaggedSourceExitEffects.
From HybridQCP Require Import TaggedSourceFrameVC.
From HybridQCP Require Import TaggedSourceTreeAnalysis TaggedSourceTreeFootprints TaggedSourceResidualAnalysis TaggedSourceLoopEffects.
From HybridQCP Require Import EffectAnalysis TaggedSourceTreeSoundness SourceCall ResourceRewrite.
From HybridQCP Require Import TaggedSourceTreeReadiness TaggedSourceSyntaxLoop.
From HybridQCP Require Import TaggedSourceEntryLoopSoundness.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram TaggedSourceEntryResources.
From HybridQCP Require Import TaggedSourcePrefixAgreement TaggedSourcePartialEntryLoop.
From HybridQCP Require Import ScopeExitCPS.
From HybridQCP Require Import CPSProgramContractReady TreeContractReady ContractEntryLoop.
Section ContractTree.
Variable call_pre:nat->list nat->world->Prop.
Let prepared pred nl specs impl body :=tree_contract_source_ready pred nl specs call_pre impl body.
Section PartialInterfaces.
Variable canonical:symcheck.
Variable table:read_predicate_table.
Record tagged_contract_tree_interfaces nl cert check wu cu du lu specs impl demand checker :Prop := {
 tagged_contract_tree_base_interfaces :partitioned_ready_interfaces canonical table call_pre nl cert check wu cu specs impl demand checker;
 tagged_contract_tree_finite_calls :functions_preserve_finiteness impl ;
 tagged_contract_tree_declare_sound :declaration_updater_sound(recursive_read_predicates canonical table nl)nl du;
 tagged_contract_tree_declare_scoped :declaration_updater_scoped du;
 tagged_contract_tree_leave_sound :leave_updater_sound(recursive_read_predicates canonical table nl)nl lu;
 tagged_contract_tree_leave_scoped :leave_updater_scoped lu
}.
End PartialInterfaces.
Definition tagged_contract_ready_result pred nl specs impl rho w n p Q :=
 prepared pred nl specs impl p rho w /\forall after,tagged_tree_runs impl rho w p after ->program_post pred nl rho n after Q.
Lemma tagged_contract_ready_result_rebase specs pred nl impl rho rho1 w n n1 p Q :
 agrees_below n rho rho1 ->n<=n1 ->below n(tagged_tree_vars specs p) ->
 tagged_contract_ready_result pred nl specs impl rho1 w n1 p Q ->tagged_contract_ready_result pred nl specs impl rho w n p Q.
Proof.
 intros Agree Le Vars[[Safe Ready]All]; split.
 - split.
   + eapply tree_contract_ready_agree; [|exact Safe]. intros z Member; apply Agree,Vars,Member.
   + eapply tagged_tree_calls_ready_agree; [|exact Ready]. intros z Member; apply Agree,Vars,Member.
 - intros after Run; apply(@program_post_weaken pred nl rho rho1 n n1 after Q Agree Le),All.
   eapply(@tagged_tree_runs_agree specs); [exact Run|]. intros z Member; symmetry; apply Agree,Vars,Member.
Qed.
Lemma tagged_contract_ready_result_if_true pred nl specs impl rho w n g a b v Q :
 cevaluates rho w g v ->v<>0 ->tagged_contract_ready_result pred nl specs impl rho w n a Q ->
 tagged_contract_ready_result pred nl specs impl rho w n(TConditional g a b)Q.
Proof.
 intros Eval NZ[[Safe Ready]All]; split.
 - split.
   + exists v; split; [exact Eval|]; split; [auto|intro Zero; contradiction].
   + eapply tagged_ready_if_true; eassumption.
 - intros after Run; inversion Run; subst; [apply All; assumption|].
   assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Lemma tagged_contract_ready_result_if_false pred nl specs impl rho w n g a b Q :
 cevaluates rho w g 0 ->tagged_contract_ready_result pred nl specs impl rho w n b Q ->
 tagged_contract_ready_result pred nl specs impl rho w n(TConditional g a b)Q.
Proof.
 intros Eval[[Safe Ready]All]; split.
 - split.
   + exists 0; split; [exact Eval|]; split; [intro NZ; contradiction|auto].
   + eapply tagged_ready_if_false; eassumption.
 - intros after Run; inversion Run; subst; [|apply All; assumption].
   assert(v=0)by(eapply cevaluates_deterministic; eauto); contradiction.
Qed.
Theorem checked_tagged_contract_entry_while fuel canonical table nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final demand checker :
 tagged_contract_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_entry_loop_resources(recursive_read_predicates canonical table nl)nl specs check config rho s w n loc body ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(prepared(recursive_read_predicates canonical table nl)nl specs impl body)(fun rho w after=>tagged_tree_runs impl  rho w body after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
 exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s(TWhile loc inv guard body)n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_contract_ready_result(recursive_read_predicates canonical table nl)nl specs impl rho w n(TWhile loc inv guard body)Q.
Proof.
 intros Interfaces[Selected[frame[SubFrame[Heap[PrivatePolicy EntryScope]]]]]Body Model Wf Bound Fin Vars Keep Run Valid.
 pose proof(tagged_contract_tree_base_interfaces Interfaces)as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Precondition Selectors].
 cbn[tagged_tree_vars]in Vars; apply below_app in Vars as[Bi Vars]; apply below_app in Vars as[Bg Bb].
 cbn[exec_tagged_tree]in Run; rewrite Selected in Run.
 destruct(@tagged_loop_outcome_from_contract_entry call_pre fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert(tagged_keep_body(config loc s))(tagged_keep_consume(config loc s))(tagged_private(config loc s))loc
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 body s w inv guard n frame log Q final Policy
 ltac:(intros st next ll K KK v H; apply exec_tagged_tree_keeps_log; assumption)Body Contracts(tagged_contract_tree_finite_calls Interfaces)
 Model Wf Bound Fin Bb Bi Bg Keep SubFrame Heap PrivatePolicy EntryScope Run Valid)as[Prefixes All].
 split.
 - split.
   + intros count reached Prefix; destruct(Prefixes count reached Prefix)as[[F[G Inv]]Safe]; split; [exact G|].
     intros value Eval NZ; exact(proj1(Safe value Eval NZ)).
   + intros count reached Prefix value Eval NZ; exact(proj2(proj2(Prefixes count reached Prefix)value Eval NZ)).
 - intros after Actual; destruct(tagged_while_runs_has_prefix Actual)as[count[Prefix Zero]]; exact(All count after Prefix Zero).
Qed.

End ContractTree.
