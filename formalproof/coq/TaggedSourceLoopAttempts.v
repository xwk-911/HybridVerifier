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
(* The continuation still receives the consumed entry frame. Exit-state
   reconstruction must be supplied before this becomes a full while executor. *)
Definition tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q :=
 let '(seed,ns):=loop_seed kb selected s n in
 loop_checks s loc guard
 (fun ll=>tagged_check_framed_with fuel canonical check table nl cert kc run seed invariant guard ns ll)
 (fun ll=>tagged_consume_loop_entry fuel canonical check table nl cert kc select s invariant guard n ll Q)log.
Lemma tagged_loop_entry_attempts_keeps fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q :
 body_keeps_log run ->(forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q)).
Proof.
 intros Body Keep v H; unfold tagged_loop_entry_attempts; destruct(loop_seed kb selected s n).
 apply loop_checks_keeps_log; [intros ll u Hu; apply tagged_framed_with_keeps_log; assumption|
 intros ll u Hu; apply tagged_consume_loop_entry_keeps; assumption|exact H].
Qed.
Theorem tagged_source_prefixes_with fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho cert kb kc selected select loc run vars safe runs s w invariant guard n log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->body_keeps_log run ->
 body_sound(recursive_read_predicates canonical table nl)nl run vars safe runs ->body_agrees vars safe runs ->
 (forall before after,finite_world before ->runs rho before after ->finite_world after) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->finite_world w ->
 below n vars ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->(forall next,preserves_log(Q next)) ->
 (forall count reached,body_prefix runs rho guard w count reached ->
 seed_realizes(recursive_read_predicates canonical table nl)nl rho n(fst(loop_seed kb selected s n))(snd(loop_seed kb selected s n))reached) ->
 tagged_loop_entry_attempts fuel canonical check table nl cert kb kc selected select loc run s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 forall count reached,body_prefix runs rho guard w count reached ->
 tagged_cutpoint(recursive_read_predicates canonical table nl)nl rho invariant guard reached /\
 forall value,cevaluates rho reached guard value ->value<>0 ->safe rho reached.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage rho cert kb kc selected select loc run vars safe runs s w invariant guard n log Q final
 Policy Keep Body Agree Finite Model Wf Bound Fin Bvars Bi Bg Qkeep Seeds Run Valid.
 unfold tagged_loop_entry_attempts in Run.
 destruct(loop_seed kb selected s n)as[seed ns]eqn:Seed; cbn in Seeds.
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
 - eapply tagged_framed_prefixes_with; eassumption.
 - intros count reached Prefix.
   destruct(@false_guard_has_no_iteration runs rho guard w count reached(Recovery eq_refl)Prefix)as[-> ->].
   split; [exact Initial|]. intros value Eval NZ; exfalso; apply NZ.
   eapply cevaluates_deterministic; [exact Eval|exact(Recovery eq_refl)].
Qed.
