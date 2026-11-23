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
Definition tagged_syntax_loop_resources pred nl specs check(config:tagged_loop_configuration)rho s w n loc body :=
 tagged_modified(config loc s)=select_havoc check s(tagged_tree_write_hints body) /\
 exists frame,subperm frame(wperm w) /\
 tagged_tree_analyzed_heap pred nl specs rho(wenv w)body(filter(tagged_keep_body(config loc s))(h(freeze s)))(wmem w)frame /\
 forall rho1 residual private,agrees_below n rho rho1 ->
 heap_meaning pred rho(h(freeze(selected_private_context(tagged_private(config loc s))s)))(wmem w)private ->
 heap_meaning pred rho1(h(freeze residual))(wmem w)private ->subperm private(wperm w) ->
 subperm private frame /\tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))pred nl specs rho1(wenv w)body(h(freeze residual))(wmem w)private.
Fixpoint tagged_tree_syntax_resources pred nl specs check config p :Prop :=match p with
 |TProgram _=>True
 |TSequence a b|TConditional _ a b=>tagged_tree_syntax_resources pred nl specs check config a /\tagged_tree_syntax_resources pred nl specs check config b
 |TLocal _ _ _ body=>tagged_tree_syntax_resources pred nl specs check config body
 |TWhile loc inv guard body=>tagged_tree_syntax_resources pred nl specs check config body /\
 forall s w rho n,models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->finite_world w ->
 tagged_syntax_loop_resources pred nl specs check config rho s w n loc body
 |TRewrite _ _ _ select upd=>selector_scoped select /\rewrite_updater_scoped upd end.
Definition tagged_ready_result pred nl specs impl rho w n p Q :=
 tagged_tree_ready_safe pred nl specs impl p rho w /\forall after,tagged_tree_runs impl rho w p after ->program_post pred nl rho n after Q.
Theorem checked_tagged_syntax_while fuel canonical table nl impl rho cert check wu cu du lu specs code config loc inv guard body s w n log Q final demand checker :
 tagged_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_syntax_loop_resources(recursive_read_predicates canonical table nl)nl specs check config rho s w n loc body ->
 body_sound(recursive_read_predicates canonical table nl)nl
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 (tagged_tree_vars specs body)(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body)(fun rho w after=>tagged_tree_runs impl rho w body after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs(TWhile loc inv guard body)) ->(forall next,preserves_log(Q next)) ->
 exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s(TWhile loc inv guard body)n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 tagged_ready_result(recursive_read_predicates canonical table nl)nl specs impl rho w n(TWhile loc inv guard body)Q.
Proof.
 intros Interfaces[Selected[frame[SubFrame[Heap ExitAnalysis]]]]Body Model Wf Bound Fin Vars Keep Run Valid.
 pose proof(tagged_tree_base_interfaces Interfaces)as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 cbn[tagged_tree_vars]in Vars; apply below_app in Vars as[Bi Vars]; apply below_app in Vars as[Bg Bb].
 cbn[exec_tagged_tree]in Run; rewrite Selected in Run.
 destruct(@tagged_loop_outcome_from_syntax fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert(tagged_keep_body(config loc s))(tagged_keep_consume(config loc s))(tagged_private(config loc s))loc
 (fun st next ll K=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config st body next ll K)
 body s w inv guard n frame log Q final Policy
 ltac:(intros st next ll K KK v H; apply exec_tagged_tree_keeps_log; assumption)Body Contracts(tagged_tree_finite_calls Interfaces)
 Model Wf Bound Fin Bb Bi Bg Keep SubFrame Heap ExitAnalysis Run Valid)as[Prefixes All].
 split.
 - split.
   + intros count reached Prefix; destruct(Prefixes count reached Prefix)as[[F[G Inv]]Safe]; split; [exact G|].
     intros value Eval NZ; exact(proj1(Safe value Eval NZ)).
   + intros count reached Prefix value Eval NZ; exact(proj2(proj2(Prefixes count reached Prefix)value Eval NZ)).
 - intros after Actual; destruct(tagged_while_runs_has_prefix Actual)as[count[Prefix Zero]]; exact(All count after Prefix Zero).
Qed.
