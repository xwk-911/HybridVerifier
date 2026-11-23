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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceLoopAttempts TaggedSourceTree TaggedSourceTreeEffects TaggedSourceTreeFrames PartitionedSourceTemplateCall StructuredFrames StructuredEffects HybridEffects.
From HybridQCP Require Import TaggedSourcePrefixEffects TaggedSourceTreeAnalysis TaggedSourceTreeFootprints.
From HybridQCP Require Import EffectAnalysis.
From HybridQCP Require Import CallPrefixSafety PartitionedSourcePartialContract.
From HybridQCP Require Import TaggedSourcePrefixAgreement TaggedSourcePartialPrefixEffects.
From HybridQCP Require Import TreeContractReady ContractLoopPrefixEffects.
Section ContractSyntax.
Variable call_pre:nat->list nat->world->Prop.
Let prepared pred nl specs impl body :=tree_contract_source_ready pred nl specs call_pre impl body.
Theorem tagged_source_prefixes_from_contract_syntax fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc select loc run body s w invariant guard n po log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (prepared(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs impl  rho w body after) ->(forall fn,source_partial_contract(recursive_read_predicates canonical table nl)nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness impl  ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm po(wperm w) ->
 tagged_tree_analyzed_heap(recursive_read_predicates canonical table nl)nl specs rho(wenv w)body(filter kb(h(freeze s)))(wmem w)po ->
 tagged_loop_entry_attempts fuel canonical check table nl cert kb kc (select_havoc check s(tagged_tree_write_hints body)) select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl  rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 (exists events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs impl rho guard body w count reached events) /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(prepared(recursive_read_predicates canonical table nl)nl specs impl body) rho reached.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc select loc run body s w invariant guard n po log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Subo Heap Run Valid.
 eapply tagged_source_prefixes_from_contract_effects; try eassumption.
 intros count reached events Effects.
 eapply tagged_tree_scope_from_syntax; [exact Effects|exact Subo|].
 eapply tagged_tree_analyzed_scope; eassumption.
Qed.

End ContractSyntax.
