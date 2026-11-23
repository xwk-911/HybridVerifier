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
From HybridQCP Require Import BorrowedLoopEntry ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import ObservedLoopCutpoints ObservedLoopEntry.

From HybridQCP Require Import DeclarationCPS FiniteExecution ObservedLoopExecutor ObservedLoopSafety ObservedSourceTree.
From HybridQCP Require Import SupportedObservedEffects SupportedObservedTreeEffects SupportedObservedEffectAgreement SupportedObservedLoopResources
 VerifiedObservedLoopCutpoints VerifiedObservedLoopExecutor VerifiedObservedLoopSafety.
From HybridQCP Require Import CertifiedSupportedObservedLoop CertifiedSupportedObservedReadiness VerifiedObservedLoopEvidence.
From HybridQCP Require Import StructuredEffects ObservedSupportedCallFrame.
From HybridQCP Require Import ObservedTreeReadiness ObservedSourceTree.
From HybridQCPWork Require Import ObservedContractValuation ScopedObservedTreeInterfaces ScopedObservedLoop.
Section TreeReadiness.
Variable fuel:nat.
Variable canonical check:symcheck.
Variable table:nat->read_predicate_declaration.
Variable nl:nl_interpretation.
Variable demand:nl_demand.
Variable checker:hybrid_vc->bool.
Hypothesis Checker:checker_sound(recursive_read_predicates canonical table nl)nl checker.
Hypothesis Canonical:symcheck_sound canonical.
Hypothesis Sound:symcheck_sound check.
Hypothesis Local:nl_footprint_local nl.
Hypothesis Demand:nl_demand_sound nl demand.
Hypothesis Accepted:forall id,verify_scoped_declaration canonical table nl demand id checker=true.
Hypothesis Coverage:forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin.
Variable cert:precision_policy.
Variable keep:resource->bool.
Variable impl:function_semantics.
Variable pre post:nat->read_formula.
Variable body:tagged_statement.
Variable run:access_tree_executor.
Hypothesis RunKeep:access_tree_keeps run.
Hypothesis BodyCorrect:scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post body run.
Hypothesis BodyReady:scoped_observed_tree_calls_checker(recursive_read_predicates canonical table nl)nl demand impl pre post body run.
Theorem scoped_certified_supported_loop_correct :policy_sound(recursive_read_predicates canonical table nl)cert ->
 forall kb selected select loc invariant guard,
 scoped_observed_tree_correct(recursive_read_predicates canonical table nl)nl demand impl pre post(TWhile loc invariant guard body)
 (fun tags s n log Q=>exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q).
Proof.
 intros Policy kb selected select loc invariant guard rho w after tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid Actual.
 assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body))as BodyContext.
 { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
 cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bb].
 destruct Access as[seen[Part[Apart Sub]]].
 set(stable:=union_perm seen protected).
 assert(subperm seen stable)as SeenStable by(intros x H; left; exact H).
 assert(subperm protected stable)as ProtectedStable by(intros x H; right; exact H).
 assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Part))x Own Read)|exact(Apart x Own Private)]).
 assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Part))); right; exact Read|apply Sub,Private]).
 destruct(@exec_scoped_certified_loop_preserves fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep impl pre post body run RunKeep BodyCorrect BodyReady
 rho n tags s w owned seen stable invariant guard kb selected select loc log Q final
 Policy BodyContext Model Wf Bound Shape Part SeenStable OwnedStable StableSub Bi Bg Bb Keep Checked Valid)as[Prefixes All].
 eapply observed_frame_restrict; [exact ProtectedStable|exact(proj1(All after Actual))].
Qed.
Theorem scoped_certified_supported_loop_calls_ready :policy_sound(recursive_read_predicates canonical table nl)cert ->
 forall kb selected select loc invariant guard,
 scoped_observed_tree_calls_checker(recursive_read_predicates canonical table nl)nl demand impl pre post(TWhile loc invariant guard body)
 (fun tags s n log Q=>exec_certified_supported_loop demand fuel canonical check table nl cert kb keep selected select loc pre body run tags s invariant guard n log Q).
Proof.
 intros Policy kb selected select loc invariant guard rho w tags s n log Q final owned protected Context Model Wf Bound Vars Shape Access Keep Checked Valid.
 assert(observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(borrowed_tree_vars pre post body))as BodyContext.
 { eapply observed_context_restrict; [|exact Context]. intros z H; cbn; apply in_or_app; right; apply in_or_app; right; exact H. }
 cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[Bi Rest]; apply below_app in Rest as[Bg Bb].
 destruct Access as[seen[Part[Apart Sub]]].
 set(stable:=union_perm seen protected).
 assert(subperm seen stable)as SeenStable by(intros x H; left; exact H).
 assert(subperm protected stable)as ProtectedStable by(intros x H; right; exact H).
 assert(disjoint owned stable)as OwnedStable by(intros x Own[Read|Private]; [exact(proj1(proj2(proj2 Part))x Own Read)|exact(Apart x Own Private)]).
 assert(subperm stable(wperm w))as StableSub by(intros x[Read|Private]; [apply(proj2(proj2(proj2 Part))); right; exact Read|apply Sub,Private]).
 pose proof(@exec_scoped_certified_loop_evidence fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 cert keep impl pre post body run RunKeep BodyCorrect BodyReady
 (fun r w=>supported_tree_calls_ready(recursive_read_predicates canonical table nl)nl demand pre impl r w body)
 ltac:(intros r r' before Agree Ready; exact(@supported_tree_calls_ready_agree body(recursive_read_predicates canonical table nl)nl demand pre post impl r r' before Agree Ready))BodyReady
 rho n tags s w owned seen stable invariant guard kb selected select loc log Q final
 Policy BodyContext Model Wf Bound Shape Part SeenStable OwnedStable StableSub Bi Bg Bb Keep Checked Valid)as Ready.
 intros count reached Prefix value Eval Nonzero; exact(proj2(Ready count reached Prefix)value Eval Nonzero).
Qed.
End TreeReadiness.
