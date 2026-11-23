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
From HybridQCP Require Import EffectAnalysis TaggedSourceTreeSoundness.
From HybridQCP Require Import TaggedSourceTreeReadiness.
Theorem tagged_loop_outcome_from_syntax fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc select loc run body s w invariant guard n frame log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs impl rho w body after) ->(forall fn,source_declared_contract(recursive_read_predicates canonical table nl)nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness impl ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 tagged_tree_analyzed_heap(recursive_read_predicates canonical table nl)nl specs rho(wenv w)body(filter kb(h(freeze s)))(wmem w)frame ->
 (forall rho1 residual private,agrees_below n rho rho1 ->
 heap_meaning (recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 heap_meaning (recursive_read_predicates canonical table nl)rho1(h(freeze residual))(wmem w)private ->subperm private(wperm w) ->
 subperm private frame /\
 tagged_tree_scoped_heap (select_havoc check s(tagged_tree_write_hints body))(recursive_read_predicates canonical table nl)nl specs rho1(wenv w)body
 (h(freeze residual))(wmem w)private) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc (select_havoc check s(tagged_tree_write_hints body)) select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) rho reached) /\
 forall count after,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after ->
 cevaluates rho after guard 0 ->program_post (recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc select loc run body s w invariant guard n frame log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Heap ExitAnalysis Run Valid.
 eapply tagged_loop_outcome_from_effects; try eassumption.
 - intros count reached events Effects.
   eapply tagged_tree_scope_from_syntax; [exact Effects|exact SubFrame|].
   eapply tagged_tree_analyzed_scope; eassumption.
 - intros rho1 residual private Agree PrivateOriginal PrivateResidual PrivateSub.
   destruct(ExitAnalysis rho1 residual private Agree PrivateOriginal PrivateResidual PrivateSub)as[Included Scope].
   split; [exact Included|]. intros count after events Effects.
   eapply tagged_residual_scope_from_syntax; [exact Effects| |exact PrivateSub|exact Scope].
   apply (bounded_agreement (n:=n)); [apply below_app; split; assumption|exact Agree].
Qed.

Theorem tagged_recursive_loop_outcome_from_syntax fuel canonical check table nl demand checker :
 forall specs impl rho cert wu cu du lu code config kb kc select loc body s w invariant guard n frame log Q final,
 tagged_tree_interfaces canonical table nl cert check wu cu du lu specs impl demand checker ->
 tagged_tree_resources(recursive_read_predicates canonical table nl)nl specs impl check config body ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 tagged_tree_analyzed_heap(recursive_read_predicates canonical table nl)nl specs rho(wenv w)body(filter kb(h(freeze s)))(wmem w)frame ->
 (forall rho1 residual private,agrees_below n rho rho1 ->
 heap_meaning (recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 heap_meaning (recursive_read_predicates canonical table nl)rho1(h(freeze residual))(wmem w)private ->subperm private(wperm w) ->
 subperm private frame /\
 tagged_tree_scoped_heap (select_havoc check s(tagged_tree_write_hints body))(recursive_read_predicates canonical table nl)nl specs rho1(wenv w)body
 (h(freeze residual))(wmem w)private) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc (select_havoc check s(tagged_tree_write_hints body)) select loc (fun s n log Q=>exec_tagged_tree fuel canonical table nl cert check wu cu du lu specs code config s body n log Q) s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) rho reached) /\
 forall count after,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after ->
 cevaluates rho after guard 0 ->program_post (recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros specs impl rho cert wu cu du lu code config kb kc select loc body s w invariant guard n frame log Q final
 Interfaces Resources Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Heap ExitAnalysis Run Valid.
 pose proof(tagged_tree_base_interfaces Interfaces)as Base.
 destruct Base as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 eapply tagged_loop_outcome_from_syntax; try eassumption.
 - intros st next ll K Keep v Member; apply exec_tagged_tree_keeps_log; assumption.
 - apply tagged_tree_ready_body with(demand:=demand)(checker:=checker); assumption.
 - exact(tagged_tree_finite_calls Interfaces).
Qed.
