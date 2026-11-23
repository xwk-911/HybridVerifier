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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedLoopSeed TaggedSourceLoopBody RecursiveLoopPrefixes
 SourceEntryWorldTransfer StructuredFrames HybridEffects BorrowedWriteEffect Havoc MemoryFrame LoopAfter.
From HybridQCP Require Import BorrowedLoopBody BorrowedProgram.

From HybridQCP Require Import TaggedSourceTree BorrowedLoopCutpoints BorrowedCallPartition LoopControl.
From HybridQCP Require Import BorrowedLoopEntry.

From HybridQCP Require Import DeclarationCPS ScopeExitCPS BorrowedSourceCallSound BorrowedProgramAssignment CallPrefixSafety BorrowedTreeSound BorrowedLoopExecutor BorrowedRewriteTree BorrowedProgramInstance BorrowedProgramFrameInstance BorrowedPrefixSafety
 TaggedTreePrefixSafety TaggedTreePrefixMachine FiniteExecution SourceCall ResourceRewrite.
From HybridQCP Require Import BorrowedLoopSafety BorrowedTreeSafety BorrowedTreeReadiness.

From HybridQCP Require Import BorrowedSourceTree ConsumeBounds ObservedReadPartition ObservedProgramFrameSound ObservedProgram ObservedPrefixSafety.
From HybridQCP Require Import ObservedTreeReadiness ObservedLoopExecutor ObservedLoopSafety ObservedRewrite.

From HybridQCP Require Import ObservedSourceTree.
From HybridQCPWork Require Import ObservedSupportedCallFrame SupportedObservedSourceTree SupportedObservedProgram.
Theorem exec_source_supported_observed_tree_preserves fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall(impl:function_semantics)pre post cert keep select write_update call_update du lu code config own_select,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn(pre fn)(post fn)) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 declaration_updater_sound(recursive_read_predicates canonical table nl)nl du ->declaration_updater_scoped du ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl lu ->leave_updater_scoped lu ->
 forall p,borrowed_source_tree_ready(recursive_read_predicates canonical table nl)nl impl pre post config p ->
 forall rho w tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(borrowed_tree_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_source_supported_observed_tree demand fuel canonical check table nl cert keep select write_update call_update du lu code pre post config own_select p tags s n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall after,tagged_tree_runs impl rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post cert keep select write_update call_update du lu code config own_select
 Policy Contracts WU WS CU CS DU DS LU LS.
 set(pred:=recursive_read_predicates canonical table nl)in *.
 set(ProgramRun:=fun p tags s n log Q=>exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q).
 set(Loop:=source_observed_loop demand fuel canonical check table nl cert config).
 set(Rewrite:=observed_rewrite_executor pred nl cert check code own_select).
 set(Ready:=borrowed_source_tree_ready pred nl impl pre post config).
 assert(forall a b,Ready(TSequence a b) ->Ready a /\Ready b)as ReadySeq by(intros a b H; exact H).
 assert(forall g a b,Ready(TConditional g a b) ->Ready a /\Ready b)as ReadyIf by(intros g a b H; exact H).
 assert(forall loc x T body,Ready(TLocal loc x T body) ->Ready body)as ReadyLocal by(intros loc x T body H; exact H).
 assert(forall loc inv g body,Ready(TWhile loc inv g body) ->Ready body)as ReadyWhile by(intros loc inv g body H; exact(proj1 H)).
 assert(forall p,access_tree_keeps(ProgramRun p))as ProgramKeep.
 { intros p tags s n log Q Keep v H; apply exec_access_program_keeps;
   [apply prepared_access_assignment_keeps|apply supported_observed_access_call_keeps|exact Keep|exact H]. }
 assert(forall loc inv g body,access_tree_keeps body ->access_tree_keeps(Loop loc inv g body))as LoopKeep by(apply source_observed_loop_keeps).
 assert(forall loc lhs rhs choose upd,access_tree_keeps(Rewrite loc lhs rhs choose upd))as RewriteKeep by(apply observed_rewrite_executor_keeps).
 assert(forall p,Ready(TProgram p) ->observed_tree_correct pred nl impl pre post(TProgram p)(ProgramRun p))as ProgramCorrect.
 { intros p _ rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Checked Valid Actual.
   inversion Actual; subst.
   eapply(@exec_supported_observed_program_frame_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   impl pre post cert keep select write_update call_update code Policy Contracts WU WS CU CS);
   eassumption. }
 assert(forall loc inv g body run,Ready(TWhile loc inv g body) ->access_tree_keeps run ->
 observed_tree_correct pred nl impl pre post body run ->
 observed_tree_correct pred nl impl pre post(TWhile loc inv g body)(Loop loc inv g run))as LoopCorrect.
 { intros loc inv g body run R K B.
   exact(@source_observed_loop_correct fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   cert config Policy impl pre post loc inv g body run R K B). }
 assert(forall loc lhs rhs choose upd,Ready(TRewrite loc lhs rhs choose upd) ->
 observed_tree_correct pred nl impl pre post(TRewrite loc lhs rhs choose upd)(Rewrite loc lhs rhs choose upd))as RewriteCorrect.
 { intros loc lhs rhs choose upd[SelectScope UpdateScope]. apply observed_rewrite_tree_correct; [exact Sound|exact Policy|exact UpdateScope|].
   intros st next B; apply SelectScope; [exact B|intros z F; contradiction]. }
 pose proof(@exec_observed_tree_preserves_ready fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 du lu code impl pre post ProgramRun Loop Rewrite Ready ReadySeq ReadyIf ReadyLocal ReadyWhile
 DU DS LU LS ProgramKeep LoopKeep RewriteKeep ProgramCorrect LoopCorrect RewriteCorrect)as Preserve.
 intros p R rho w tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Checked Valid after Actual.
 exact(Preserve p R rho w after tags s n log Q final owned protected Model Wf Bound Vars Shape Access Keep Checked Valid Actual).
Qed.
