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
From HybridQCP Require Import TaggedSourceTreeSoundness HavocFootprintWitness TaggedSourceLoopBody TaggedSourceLoopEntry TaggedSourceLoopExit TaggedSourceLoopOutcome LoopControl.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceFrameVC TaggedSourceTreeEffects TaggedSourceTreeFrames StructuredFrames StructuredEffects HybridEffects.
Theorem tagged_exit_scope_from_effects pred nl specs impl trace_rho rho rho1 check selected keep s residual inv guard body initial consumed count after events n frame private :
 predicates_local pred ->
 tagged_tree_effect_prefix pred nl specs impl trace_rho guard body initial count after events ->
 models pred nl rho s initial ->bounded_state n s ->below n(read_formula_vars inv) ->
 symbolic_models pred rho1(freeze residual)(transfer initial consumed) ->hopt(freeze residual)=[] ->
 subperm frame(wperm initial) ->subperm private(wperm initial) ->subperm private frame ->
 trace_scoped_heap selected pred rho(project_events events)(filter keep(h(freeze s)))(wmem initial)frame ->
 trace_scoped_heap selected pred rho1(project_events events)(h(freeze residual))(wmem initial)private ->
 vc_valid pred nl(HVC 0(freeze(fst(loop_seed keep selected s n)))
 (tagged_local_frame_goal pred nl(fst(loop_seed keep selected s n))inv)) ->
 tagged_exit_resource_scope pred nl rho rho1 check selected residual inv after.
Proof.
 intros Local Effects Model Bound Bi Residual Empty FrameSub PrivateSub Included FrameScope PrivateScope VC.
 destruct(tagged_tree_prefix_preserves Effects)as[Frame Storage].
 destruct(@trace_scoped_heap_preserved(filter keep(h(freeze s)))selected pred rho initial after(project_events events)frame
 Local Frame Storage FrameSub FrameScope)as[FrameSubAfter FrameShape].
 destruct(@trace_scoped_heap_preserved(h(freeze residual))selected pred rho1 initial after(project_events events)private
 Local Frame Storage PrivateSub PrivateScope)as[PrivateSubAfter PrivateShape].
 pose proof Model as[Heap[Cache[Env[Path NL]]]].
 assert(env_matches rho(gamma(freeze s))(wenv after))as EnvAfter by(rewrite(traced_environment Frame); exact Env).
 intros pc SubPc InvAfter; exists private; split.
 - eapply tagged_empty_cache_exit_base; [exact Residual|exact Empty|exact(traced_environment Frame)].
 - split; [exact PrivateShape|]; split; [exact PrivateSubAfter|].
   pose proof(@tagged_seed_frame_vc_separates pred nl rho s n keep selected inv after frame pc Bound Bi FrameSubAfter FrameShape
   EnvAfter Path VC SubPc InvAfter)as Separate.
   intros a Own Rest; apply(Separate a Own),Included,Rest.
Qed.
