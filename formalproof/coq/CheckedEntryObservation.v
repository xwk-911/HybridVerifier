From HybridQCP Require Import RestrictedWorldSteps.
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
From HybridQCP Require Import SourceCall TaggedSourceLoopOutcome DeclarationCPS ScopeExitCPS LexicalStack FreshCall FiniteExecution ResourceRewrite PartitionedSourceProgram.
From HybridQCP Require Import TaggedSourceTree TaggedSourceLoopFrameOutcome.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceTreeSoundness TaggedSourceTreeEffects PartitionedSourcePreconditions.
From HybridQCP Require Import TaggedSourceTreeReadiness TaggedSourceSyntaxResources.
From HybridQCP Require Import TaggedSourceSyntaxSoundness.
From HybridQCP Require Import TaggedSourceEntryResources.
From HybridQCP Require Import CallPrefixSafety TaggedTreePrefixSafety PartitionedSourcePrefixProgram.
From HybridQCP Require Import PartitionedSourcePrefixReady TaggedSourcePrefixAgreement TaggedSourcePartialTreeInterface.
From HybridQCP Require Import TaggedSourcePartialTreeSoundness FunctionReturnCleanup FunctionReturnSourcePost ParameterCleanup ParameterCleanupCPS.
From HybridQCP Require Import FunctionReturnAgreement.
From HybridQCP Require Import TaggedSourceWellFormed.
From HybridQCP Require Import TaggedReturningBody TaggedReturningMachine CallMachineReturnBind.
From HybridQCP Require Import TaggedReturningEntry CPSProgramContractReady TreeContractReady ContractTreeInterface CPSTreeContractReady.
From HybridQCP Require Import SupportedReturningBody.
From HybridQCP Require Import SupportedReturningEntry.
From HybridQCP Require Import SupportedFunctionBody SupportedTreeInterface SupportedProgramReady.
From HybridQCP Require Import ProjectedCallRelation CheckedSupportedTreeInterface CheckedSupportedProgram.
From HybridQCP Require Import CheckedSupportedFunctionBody.
From HybridQCP Require Import CheckedSupportedFunctionEntry CheckedFunctionObservation.
Theorem checked_function_entry_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final checker impl rho small full saved frame middle value after target outer require logical private :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->finite_world full ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 below n(read_formula_vars require) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)small require logical ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem small)private ->
 subperm logical(wperm small) ->subperm private(wperm small) ->disjoint logical private ->
 verify_checked_supported_function_raw demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s require body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->tagged_tree_runs impl rho full body middle ->
 return_cleanup_executes rho middle expression slots saved value after ->
 subperm outer frame ->frame_restricted_world outer target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Require Pre Heap SubLogical SubPrivate Apart Run Valid Actual Return Include Target.
 pose proof(tagged_checked_supported_tree_base_interfaces Interfaces)as Base.
 destruct Base as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Precondition Selectors].
 destruct(@well_formed_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho s small args require n logical private loc log
 (fun next entry ll=>exec_checked_supported_function_body demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots entry body expression args post next ll)
 final Model Wf Bound Args Require Pre Heap SubPrivate SubLogical Apart
 ltac:(intros next entry ll v Member; apply exec_checked_supported_function_body_keeps,Member)Run Valid)
 as(rho1 & next & entry & ll & lf & Agree & Le & Bound1 & Model1 & Wf1 & Checked & Vl & Vf).
 assert(tagged_tree_runs impl rho1 full body middle)as Actual1.
 { eapply tagged_tree_runs_agree; [exact Actual|exact(bounded_agreement BodyVars Agree)]. }
 assert(return_cleanup_executes rho1 middle expression slots saved value after)as Return1.
 { eapply return_cleanup_agree; [|exact Return]. apply bounded_agreement with(n:=n); [apply below_app; split; assumption|exact Agree]. }
 assert(env_matches rho1 bindings saved)as Saved by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings Agree)|exact Env]).
 destruct(@checked_function_nested_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots entry body expression args post next ll lf checker impl rho1 small full saved frame middle value after target outer
 Interfaces Calls Resources Rel Model1 Wf1 Bound1 Fin(@below_mono n next _ Le BodyVars)(@below_mono n next _ Le Expr)(@below_mono n next _ Le Slots)
 (@below_mono n next _ Le Bindings)Saved(@below_mono n next _ Le Args)(@below_mono n next _ Le Post)Checked Vf Actual1 Return1 Include Target)
 as[owned[Meaning[Sub Separate]]].
 exists owned; split; [|split; assumption].
 rewrite <-(@terms_agree rho rho1 args(bounded_agreement Args Agree))in Meaning.
 apply(@read_source_agree post(recursive_read_predicates canonical table nl)nl rho rho1(value::terms_denote rho args)target owned(bounded_agreement Post Agree)),Meaning.
Qed.

Theorem verified_function_entry_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n checker impl rho small full saved frame middle value after target outer require logical private :
 tagged_checked_supported_tree_interfaces frame call_pre canonical table nl cert check wu cu du lu specs impl demand checker ->
 (forall fn values small_before full_before result returned,frame_restricted_world frame small_before full_before ->call_pre fn values small_before ->
 impl fn values full_before result returned ->subperm frame(wperm returned)) ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 frame_restricted_world frame small full ->models(recursive_read_predicates canonical table nl)nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->finite_world full ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 below n(read_formula_vars require) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho args)small require logical ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem small)private ->
 subperm logical(wperm small) ->subperm private(wperm small) ->disjoint logical private ->
 verify_checked_supported_function demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s require body expression args post n checker=true ->
 tagged_tree_runs impl rho full body middle ->
 return_cleanup_executes rho middle expression slots saved value after ->
 subperm outer frame ->frame_restricted_world outer target after ->
 exists owned,read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)target post owned /\
 subperm owned(wperm target) /\disjoint owned frame.
Proof.
 intros Interfaces Calls Resources Rel Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Require Pre Heap SubLogical SubPrivate Apart Accepted Actual Return Include Target.
 unfold verify_checked_supported_function in Accepted.
 destruct(verify_checked_supported_function_raw demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots(State(freeze s)[])require body expression args post n[])as[ok logs]eqn:Run.
 apply andb_true_iff in Accepted as[-> Valid].
 eapply(@checked_function_entry_projected_post call_pre demand fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots(State(freeze s)[])body expression args post n[]logs checker impl rho small full saved frame middle value after target outer require logical private); try eassumption.
 eapply accepted_log_valid; [exact(source_checked_supported_checker(tagged_checked_supported_tree_base_interfaces Interfaces))|exact Valid].
Qed.
