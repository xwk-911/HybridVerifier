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
From HybridQCP Require Import TaggedSourceSyntaxPrefixes TaggedSourceResidualAnalysis TaggedSourceExitEffects TaggedSourcePrefixEffects.
From HybridQCP Require Import TaggedSourceScopedLoopOutcome.
From HybridQCP Require Import CallPrefixSafety PartitionedSourcePartialContract.
From HybridQCP Require Import TaggedSourcePrefixAgreement TaggedSourcePartialPrefixEffects.
From HybridQCP Require Import TaggedSourcePartialSyntaxPrefixes.
From HybridQCP Require Import TreeContractReady ContractLoopPrefixEffects ContractLoopSyntaxPrefixes.
Section ContractEntry.
Variable call_pre:nat->list nat->world->Prop.
Let prepared pred nl specs impl body :=tree_contract_source_ready pred nl specs call_pre impl body.
Theorem tagged_loop_outcome_from_contract_entry fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc select loc run body s w invariant guard n frame log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (prepared(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs impl  rho w body after) ->(forall fn,source_partial_contract(recursive_read_predicates canonical table nl)nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness impl  ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 tagged_tree_analyzed_heap(recursive_read_predicates canonical table nl)nl specs rho(wenv w)body(filter kb(h(freeze s)))(wmem w)frame ->
 private_resources(recursive_read_predicates canonical table nl)rho w select frame ->
 (forall private,heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc check s(tagged_tree_write_hints body))(recursive_read_predicates canonical table nl)nl specs rho(wenv w)body(h(freeze(selected_private_context select s)))(wmem w)private) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc (select_havoc check s(tagged_tree_write_hints body)) select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl  rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(prepared(recursive_read_predicates canonical table nl)nl specs impl body) rho reached) /\
 forall count after,body_prefix(fun rho w after=>tagged_tree_runs impl  rho w body after)rho guard w count after ->
 cevaluates rho after guard 0 ->program_post (recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc select loc run body s w invariant guard n frame log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Heap PrivatePolicy EntryScope Run Valid.
 set(selected:=select_havoc check s(tagged_tree_write_hints body))in *.
 assert(forall next,preserves_log(fun out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next ll Q))as ExitKeep.
 { intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption. }
 pose proof(@tagged_source_prefixes_from_contract_syntax call_pre fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert kb kc select loc run body s w invariant guard n frame log _ final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg ExitKeep SubFrame Heap Run Valid)as Prefixes.
 assert(forall count reached,body_prefix(fun rho w after=>tagged_tree_runs impl  rho w body after)rho guard w count reached ->
 seed_realizes(recursive_read_predicates canonical table nl)nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached)as Seeds.
 { intros count reached Prefix; destruct(Prefixes count reached Prefix)as[Cut[[events Effects]Ready]].
   eapply tagged_tree_analyzed_seed; [exact Solver|apply recursive_read_predicates_local,Local|exact Effects|exact Model|exact Bound|exact SubFrame|exact Heap]. }
 destruct(@tagged_loop_with_scoped_frame_outcome fuel canonical check table nl demand checker specs(wenv w)body
 Checker Canonical Solver Local Demand Declarations Coverage rho cert kb kc selected select loc run
 (tagged_tree_vars specs body)(prepared(recursive_read_predicates canonical table nl)nl specs impl body)
 (fun rho w after=>tagged_tree_runs impl  rho w body after)s w invariant guard n log Q final
 Policy Keep Body(tree_contract_source_ready_agrees _ _ _ call_pre _ _)
 ltac:(intros before after F Actual; exact(@tagged_tree_finite impl  rho before body after Finite Actual F))
 Model Wf Bound Fin Bvars Bi Bg Bvars EntryScope Qkeep Seeds Run Valid)as[Safe Outcome].
 split; [exact Safe|].
 destruct Outcome as(rho1 & next & consumed & residual & logical & private & reads & Eq & SubLogical & Trace & Inv & PrivateOriginal & Apart & PrivateResidual & Retained & Agree & Le & Sub & Residual & ResidualWf & ResidualBound & Empty & ResidualScope & All).
 assert(subperm private(wperm w))as PrivateSub by(intros a Own; exact(proj1(Retained a Own))).
 assert(subperm private frame)as Included by(eapply filtered_heap_is_private; [exact PrivatePolicy|exact PrivateOriginal]).
 pose proof(@tagged_loop_frame_vc_valid fuel canonical check table nl rho cert kb kc selected select loc run s w invariant guard n log Q final
 Keep Model Qkeep Run Valid)as VC.
 intros count after Prefix Zero; apply(All count after Prefix Zero).
 destruct(Prefixes count after Prefix)as[Cut[[events Effects]Ready]].
 assert(trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)frame)as FrameScope.
 { eapply tagged_tree_scope_from_syntax; [exact Effects|exact SubFrame|]. eapply tagged_tree_analyzed_scope; eassumption. }
 assert(trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho1(project_events events)(h(freeze residual))(wmem w)private)as PrivateScope.
 { eapply tagged_residual_scope_from_syntax; [exact Effects| |exact PrivateSub|exact ResidualScope].
   apply(bounded_agreement(n:=n)); [apply below_app; split; assumption|exact Agree]. }
 exact(@tagged_exit_scope_from_effects(recursive_read_predicates canonical table nl)nl specs impl rho rho rho1 check selected kb s residual invariant guard body w consumed count after events n frame private
 (@recursive_read_predicates_local canonical table nl Local)Effects Model Bound Bi Residual Empty SubFrame PrivateSub Included FrameScope PrivateScope VC).
Qed.

End ContractEntry.
