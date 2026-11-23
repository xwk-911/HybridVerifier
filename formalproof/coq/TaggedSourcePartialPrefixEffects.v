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
From HybridQCP Require Import CallPrefixSafety PartitionedSourcePartialContract PartitionedSourcePrefixProgram.
From HybridQCP Require Import TaggedSourcePartialEffects TaggedSourcePrefixAgreement.
Theorem framed_tagged_prefixes_from_partial_effects fuel canonical table nl demand checker specs impl rho cert check kb kc selected run s initial
    invariant guard body n po log final :
  checker_sound(recursive_read_predicates canonical table nl)nl checker ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 symcheck_sound canonical ->symcheck_sound check ->
  (forall fn,source_partial_contract (recursive_read_predicates canonical table nl) nl(machine_returns impl)fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
  functions_preserve_finiteness(machine_returns impl) ->body_keeps_log run ->
  body_sound (recursive_read_predicates canonical table nl) nl run(tagged_tree_vars specs body)(tagged_tree_prefix_ready_safe (recursive_read_predicates canonical table nl) nl specs impl body)
    (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after) ->
  models (recursive_read_predicates canonical table nl) nl rho s initial ->bounded_state n s ->below n(tagged_tree_vars specs body) ->
  below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->subperm po(wperm initial) ->
  tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard initial ->
  (forall count reached events,tagged_tree_effect_prefix (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho guard body initial count reached events ->
    trace_scoped_heap selected (recursive_read_predicates canonical table nl) rho(project_events events)(filter kb(h(freeze s)))(wmem initial)po) ->
  tagged_check_framed_with fuel canonical check table nl cert kc run(fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(true,final) ->
  log_valid (recursive_read_predicates canonical table nl) nl final ->
  forall count reached,body_prefix(fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after)rho guard initial count reached ->
    tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached /\
    (exists events,tagged_tree_effect_prefix (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho guard body initial count reached events) /\
    forall value,cevaluates rho reached guard value ->value<>0 ->tagged_tree_prefix_ready_safe (recursive_read_predicates canonical table nl) nl specs impl body rho reached.
Proof.
  intros Checker Local Demand Declarations Coverage Canonical Solver Contracts Finite Keep Body Model Bound Bb Bi Bg Subo Initial Scope Run Valid.
  assert(forall count reached events,tagged_tree_effect_prefix (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho guard body initial count reached events ->
    tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached ->forall value,cevaluates rho reached guard value ->value<>0 ->
    tagged_tree_prefix_ready_safe (recursive_read_predicates canonical table nl) nl specs impl body rho reached /\forall after,tagged_tree_runs(machine_returns impl) rho reached body after ->
      (exists v,cevaluates rho after guard v) /\exists pc,subperm pc(wperm after) /\read_source_meaning (recursive_read_predicates canonical table nl) nl rho [] after invariant pc)as Step.
  { intros count reached events Effects[Fin[G[pc[Sub Inv]]]]value Eval NZ.
    eapply(@tagged_framed_cutpoint_with fuel canonical check table nl cert kc run(tagged_tree_vars specs body)(tagged_tree_prefix_ready_safe (recursive_read_predicates canonical table nl) nl specs impl body)
      (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after)(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))
      rho n reached invariant guard value pc log final demand checker).
    - exact Checker.
    - exact Local.
    - exact Demand.
    - exact Declarations.
    - exact Coverage.
    - exact Canonical.
    - exact Solver.
    - exact Keep.
    - exact Body.
    - apply tagged_tree_prefix_ready_safe_agrees.
    - exact Bb.
    - exact Bi.
    - exact Bg.
    - exact Fin.
    - exact(@tagged_tree_seed_from_footprints (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho guard body initial count reached events s n kb selected po
        (@recursive_read_predicates_local canonical table nl Local) Effects Model Bound Subo(Scope count reached events Effects)).
    - exact Sub.
    - exact Inv.
    - exact Eval.
    - exact NZ.
    - exact Run.
    - exact Valid. }
  assert(forall count reached,body_prefix(fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after)rho guard initial count reached ->
    tagged_cutpoint (recursive_read_predicates canonical table nl) nl rho invariant guard reached /\exists events,tagged_tree_effect_prefix (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho guard body initial count reached events)as Prefixes.
  { intros count reached Prefix; induction Prefix.
    - split; [exact Initial|exists[]; constructor].
    - destruct IHPrefix as[Cut[ea Ea]].
      destruct(Step count before ea Ea Cut value H H0)as[[Safe Ready]All].
      destruct(All after H1)as[G I].
      destruct(@actual_tagged_tree_run_has_partial_effects (recursive_read_predicates canonical table nl) nl specs(machine_returns impl)rho before body after Contracts H1 Ready)as[eb Eb].
      split.
      + split; [exact(@tagged_tree_finite(machine_returns impl) rho before body after Finite H1(proj1 Cut))|split; assumption].
      + exists(ea++eb); eapply TTEP_step; eassumption. }
  intros count reached Prefix; destruct(Prefixes count reached Prefix)as[Cut[events Effects]].
  split; [exact Cut|]. split; [exists events; exact Effects|].
  intros value Eval NZ; exact(proj1(Step count reached events Effects Cut value Eval NZ)).
Qed.


Theorem tagged_source_prefixes_from_partial_effects fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall specs impl rho cert kb kc selected select loc run body s w invariant guard n po log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run (tagged_tree_vars specs body) (tagged_tree_prefix_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after) ->(forall fn,source_partial_contract(recursive_read_predicates canonical table nl)nl(machine_returns impl)fn(ps_private(specs fn))(ps_requires(specs fn))(ps_ensures(specs fn))) ->
 functions_preserve_finiteness(machine_returns impl) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs body) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm po(wperm w) ->
 (forall count reached events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho guard body w count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)po) ->
 tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 (exists events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho guard body w count reached events) /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_prefix_ready_safe(recursive_read_predicates canonical table nl)nl specs impl body) rho reached.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage specs impl rho cert kb kc selected select loc run body s w invariant guard n po log Q final
 Policy Keep Body Contracts Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Subo Scope Run Valid.
 unfold tagged_loop_entry_attempts in Run.
 destruct(loop_seed kb selected s n)as[seed ns]eqn:Seed.
 destruct(@loop_checks_sound(recursive_read_predicates canonical table nl)nl rho s w loc guard
 (fun ll=>tagged_check_framed_with fuel canonical check table nl cert kc run seed invariant guard ns ll)
 (fun ll=>tagged_consume_loop_entry fuel canonical check table nl cert kc select s invariant guard n ll Q)log final
 Model ltac:(intros ll v H; apply tagged_consume_loop_entry_keeps; assumption)Run Valid)
 as(rb & lb & la & Checked & After & Vb & Va & Recovery & Static).
 destruct(@tagged_consume_loop_entry_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho s w invariant guard n cert kc select lb Q la Policy Model Wf Bound Bi Bg Qkeep After Va)
 as[Guard[logical[private[reads[Sub[Trace[Inv[Heap[Apart Transfer]]]]]]]]].
 assert(tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard w)as Initial.
 { split; [exact Fin|]; split; [exact Guard|]; exists logical; auto. }
 destruct rb.
 - assert(tagged_check_framed_with fuel canonical check table nl cert kc run
     (fst(loop_seed kb selected s n))invariant guard(snd(loop_seed kb selected s n))log=(true,lb))as Checked0.
   { rewrite Seed; exact Checked. }
   exact(@framed_tagged_prefixes_from_partial_effects fuel canonical table nl demand checker specs impl rho cert check kb kc selected run
     s w invariant guard body n po log lb Checker Local Demand Declarations Coverage Canonical Solver Contracts Finite Keep Body
     Model Bound Bvars Bi Bg Subo Initial Scope Checked0 Vb).
 - intros count reached Prefix.
   destruct(@false_guard_has_no_iteration (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w body after) rho guard w count reached(Recovery eq_refl)Prefix)as[-> ->].
   split; [exact Initial|]. split; [exists[]; constructor|]. intros value Eval NZ; exfalso; apply NZ.
   eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.

Theorem tagged_program_prefixes_from_partial_effects fuel canonical check table nl demand checker :
 forall specs impl rho cert wu cu code kb kc selected select loc p s w invariant guard n po log Q final,
 partitioned_prefix_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 functions_preserve_finiteness(machine_returns impl) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n (tagged_tree_vars specs (TProgram p)) ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 subperm po(wperm w) ->
 (forall count reached events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho guard (TProgram p) w count reached events ->
 trace_scoped_heap selected(recursive_read_predicates canonical table nl)rho(project_events events)(filter kb(h(freeze s)))(wmem w)po) ->
 tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc (fun s n log Q=>exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q) s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix (fun rho w after=>tagged_tree_runs(machine_returns impl) rho w (TProgram p) after) rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 (exists events,tagged_tree_effect_prefix(recursive_read_predicates canonical table nl)nl specs(machine_returns impl)rho guard (TProgram p) w count reached events) /\
 forall value,cevaluates rho reached guard value ->value<>0 ->(tagged_tree_prefix_ready_safe(recursive_read_predicates canonical table nl)nl specs impl (TProgram p)) rho reached.
Proof.
 intros specs impl rho cert wu cu code kb kc selected select loc p s w invariant guard n po log Q final
 Interfaces Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Subo Scope Run Valid.
 destruct Interfaces as[Checker Canonical Solver Local Demand Declarations Coverage Policy WU WS CU CS Contracts CalleeSafe Selectors].
 eapply tagged_source_prefixes_from_partial_effects; try eassumption.
 - intros st next ll K Keep v Member; apply exec_partitioned_program_keeps_log; assumption.
 - apply partitioned_program_prefix_ready_body with(demand:=demand)(checker:=checker); constructor; assumption.
Qed.
