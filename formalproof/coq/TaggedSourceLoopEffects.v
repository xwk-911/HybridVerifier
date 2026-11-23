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
Theorem tagged_loop_frame_outcome_from_effects fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs impl rho w body after) ->(forall fn,source_declared_contract(recursive_read_predicates canonical table nl)nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness impl ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 (forall count reached events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs impl rho guard body w count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)frame) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) rho reached) /\
 exists rho1 next consumed residual logical private reads,
 consumed=read_logical_permission logical(union_perm logical private)reads /\subperm logical(wperm w) /\
 source_value_trace(recursive_read_predicates canonical table nl)nl rho[]w invariant logical reads /\
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical /\
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private /\
 disjoint logical private /\heap_meaning(recursive_read_predicates canonical table nl)rho1(h(freeze residual))(wmem w)private /\
 subperm private(wperm(transfer w consumed)) /\
 agrees_below n rho rho1 /\n<=next /\subperm consumed(wperm w) /\
 symbolic_models(recursive_read_predicates canonical table nl)rho1(freeze residual)(transfer w consumed) /\
 heap_wf(freeze residual) /\bounded_state next residual /\hopt(freeze residual)=[] /\
 forall count after,body_prefix (fun rho w after=>tagged_tree_runs impl rho w body after) rho guard w count after ->cevaluates rho after guard 0 ->
 tagged_exit_resource_scope(recursive_read_predicates canonical table nl)nl rho rho1 check selected residual invariant after ->
 program_post(recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Scope Run Valid.
 assert(forall next,preserves_log(fun out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next ll Q))as ExitKeep.
 { intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption. }
 pose proof(@tagged_source_prefixes_from_effects fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log _ final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg ExitKeep SubFrame Scope Run Valid)as Prefixes.
 eapply tagged_loop_with_frame_outcome; try eassumption.
 - apply tagged_tree_ready_safe_agrees.
 - intros before after FinBefore Actual; eapply tagged_tree_finite; eassumption.
 - intros count reached Prefix.
   destruct(Prefixes count reached Prefix)as[Cut[[events Effects]Ready]].
   exact(@tagged_tree_seed_from_footprints(recursive_read_predicates canonical table nl)nl specs impl rho guard body w count reached events s n kb selected frame
   (@recursive_read_predicates_local canonical table nl Local)Effects Model Bound SubFrame(Scope count reached events Effects)).
Qed.

Theorem tagged_loop_outcome_from_effects fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs impl rho w body after) ->(forall fn,source_declared_contract(recursive_read_predicates canonical table nl)nl impl fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness impl ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 (forall count reached events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs impl rho guard body w count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)frame) ->
 (forall rho1 residual private,agrees_below n rho rho1 ->
 heap_meaning (recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 heap_meaning (recursive_read_predicates canonical table nl)rho1(h(freeze residual))(wmem w)private ->subperm private(wperm w) ->
 subperm private frame /\forall count after events,
 tagged_tree_effect_prefix (recursive_read_predicates canonical table nl)nl specs impl rho guard body w count after events ->
 trace_scoped_heap selected (recursive_read_predicates canonical table nl)rho1(project_events events)(h(freeze residual))(wmem w)private) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) rho reached) /\
 forall count after,body_prefix(fun rho w after=>tagged_tree_runs impl rho w body after)rho guard w count after ->
 cevaluates rho after guard 0 ->program_post (recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Scope ExitScope Run Valid.
 assert(forall next,preserves_log(fun out ll=>tagged_reconstruct_loop_exit fuel canonical check table nl selected out invariant guard next ll Q))as ExitKeep.
 { intros next out ll v H; apply tagged_reconstruct_loop_exit_keeps; assumption. }
 pose proof(@tagged_source_prefixes_from_effects fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log _ final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg ExitKeep SubFrame Scope Run Valid)as Prefixes.
 destruct(@tagged_loop_frame_outcome_from_effects fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 specs impl rho cert kb kc selected select loc run body s w invariant guard n frame log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Scope Run Valid)as[Safe Outcome].
 split; [exact Safe|].
 destruct Outcome as(rho1 & next & consumed & residual & logical & private & reads & Eq & SubLogical & Trace & Inv & PrivateOriginal & Apart & PrivateResidual & Retained & Agree & Le & Sub & Residual & ResidualWf & ResidualBound & Empty & All).
 assert(subperm private(wperm w))as PrivateSub by(intros a Own; exact(proj1(Retained a Own))).
 destruct(ExitScope rho1 residual private Agree PrivateOriginal PrivateResidual PrivateSub)as[Included ResidualScope].
 pose proof(@tagged_loop_frame_vc_valid fuel canonical check table nl rho cert kb kc selected select loc run s w invariant guard n log Q final
 Keep Model Qkeep Run Valid)as VC.
 intros count after Prefix Zero; apply(All count after Prefix Zero).
 destruct(Prefixes count after Prefix)as[Cut[[events Effects]Ready]].
 exact(@tagged_exit_scope_from_effects(recursive_read_predicates canonical table nl)nl specs impl rho rho rho1 check selected kb s residual invariant guard body w consumed count after events n frame private
 (@recursive_read_predicates_local canonical table nl Local)Effects Model Bound Bi Residual Empty SubFrame PrivateSub Included
 (Scope count after events Effects)(ResidualScope count after events Effects)VC).
Qed.

Theorem tagged_program_loop_outcome_from_effects fuel canonical check table nl demand checker :
 forall specs impl rho cert wu cu code kb kc selected select loc p s w invariant guard n frame log Q final,
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 functions_preserve_finiteness impl ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs (TProgram p)) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm frame(wperm w) ->
 (forall count reached events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs impl rho guard (TProgram p) w count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)frame) ->
 (forall rho1 residual private,agrees_below n rho rho1 ->
 heap_meaning (recursive_read_predicates canonical table nl)rho(h(freeze(selected_private_context select s)))(wmem w)private ->
 heap_meaning (recursive_read_predicates canonical table nl)rho1(h(freeze residual))(wmem w)private ->subperm private(wperm w) ->
 subperm private frame /\forall count after events,
 tagged_tree_effect_prefix (recursive_read_predicates canonical table nl)nl specs impl rho guard (TProgram p) w count after events ->
 trace_scoped_heap selected (recursive_read_predicates canonical table nl)rho1(project_events events)(h(freeze residual))(wmem w)private) ->
 exec_tagged_loop_with fuel canonical check table nl cert kb kc selected select loc (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q) s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (forall count reached,body_prefix (fun rho w after=>tagged_tree_runs impl rho w (TProgram p) after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_ready_safe(recursive_read_predicates canonical table nl)nl specs impl (TProgram p)) rho reached) /\
 forall count after,body_prefix(fun rho w after=>tagged_tree_runs impl rho w (TProgram p) after)rho guard w count after ->
 cevaluates rho after guard 0 ->program_post (recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros specs impl rho cert wu cu code kb kc selected select loc p s w invariant guard n frame log Q final
 Interfaces Finite Model Wf Bound Fin Bvars Bi Bg Qkeep SubFrame Scope ExitScope Run Valid.
 destruct Interfaces as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts Selectors].
 eapply tagged_loop_outcome_from_effects; try eassumption.
 - intros st next ll K Keep v Member; apply exec_partitioned_program_keeps_log; assumption.
 - apply partitioned_program_ready_body with(demand:=demand)(checker:=checker); constructor; assumption.
Qed.
