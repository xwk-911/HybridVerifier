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
From HybridQCP Require Import TaggedTreePrefixMachine TaggedTreePrefixCorrespondence.
From HybridQCP Require Import TaggedReturningBody CallMachineReturnBind.
Definition tagged_returning_machine impl rho body expression slots saved :=
 return_bind_machine(tree_operational_machine impl rho body)
 (fun _ middle value after=>return_cleanup_executes rho middle expression slots saved value after).
Theorem tagged_returning_machine_returns_iff impl rho body expression slots saved before value after :
 machine_returns(tagged_returning_machine impl rho body expression slots saved)0[]before value after <->
 exists middle,tagged_tree_runs(machine_returns impl)rho before body middle /\return_cleanup_executes rho middle expression slots saved value after.
Proof.
 split.
 - intro Run; destruct(return_bind_returns_sound Run)as[marker[middle[Body Return]]].
   exists middle; split; [exact(proj2(tree_machine_returns_sound Body))|exact Return].
 - intros[middle[Body Return]]; eapply return_bind_returns_complete;
   [apply tree_machine_returns_complete,Body|exact Return].
Qed.
Theorem exec_tagged_returning_machine_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final demand checker impl rho w saved :
 tagged_partial_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_entry_resources(recursive_read_predicates canonical table nl)nl specs check config body ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n(tagged_tree_vars specs body) ->below n(cexpr_vars expression) ->below n(cleanup_slot_vars slots) ->
 below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->below n(terms_vars args) ->below n(read_formula_vars post) ->
 exec_tagged_returning_body fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 machine_call_safe(tagged_returning_machine impl rho body expression slots saved)0[]w /\
 forall value after,machine_returns(tagged_returning_machine impl rho body expression slots saved)0[]w value after ->
 finite_world after /\wenv after=saved /\exists owned,subperm owned(wperm after) /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)after post owned.
Proof.
 intros Interfaces Resources Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid.
 destruct(@exec_tagged_returning_body_sound fuel canonical check table nl cert wu cu du lu specs code config loc bindings slots s body expression args post n log final demand checker impl rho w saved
 Interfaces Resources Model Wf Bound Fin BodyVars Expr Slots Bindings Env Args Post Run Valid)as[[Safe Ready]All].
 split.
 - apply return_bind_machine_safe; [apply tagged_tree_prefix_safe_operational,Safe|].
   intros marker middle Body; exact(proj1(All middle(proj2(tree_machine_returns_sound Body)))).
 - intros value after Returned; apply tagged_returning_machine_returns_iff in Returned as[middle[Body Return]].
   exact(proj2(All middle Body)value after Return).
Qed.
