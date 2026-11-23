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
From HybridQCP Require Import TaggedSourceLoopGuard LoopAfter Havoc HavocExit TracedLoopExit.
Import ListNotations.
Set Implicit Arguments.
Definition tagged_produce_exit_guarded fuel canonical check table nl s invariant guard n log Q :=
 tagged_produce_guarded fuel canonical check table nl s invariant(negate_guard guard)n log Q.
Lemma tagged_produce_exit_guarded_keeps fuel canonical check table nl s invariant guard n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(tagged_produce_exit_guarded fuel canonical check table nl s invariant guard n log Q)).
Proof. apply tagged_produce_guarded_keeps. Qed.
Theorem tagged_produce_exit_guarded_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w invariant guard n private logical log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem w)private ->subperm private(wperm w) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical private ->
 cevaluates rho w guard 0 ->(forall next,preserves_log(Q next)) ->
 tagged_produce_exit_guarded fuel canonical check table nl s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_post(recursive_read_predicates canonical table nl)nl rho n w Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage rho s w invariant guard n private logical log Q final
 Model Wf Bound Bi Bg Heap Subo Inv Subc D Guard Keep Run Valid.
 destruct(@tagged_produce_guarded_sound fuel canonical check table nl demand checker Checker Canonical Solver Local Demand Declarations Coverage
 rho s w invariant(negate_guard guard)1 n private logical log Q final Model Wf Bound Bi Bg Heap Subo Inv Subc D
 (negate_false_guard Guard)ltac:(discriminate)Keep Run Valid)
 as(rho1 & next & out & ll & lf & A & Le & B & M & W & End & VL & VF).
 exists rho1,next,out,ll,lf; tauto.
Qed.
Definition tagged_reconstruct_loop_exit fuel canonical check table nl selected s invariant guard n log Q :=
 let '(base,next):=loop_exit_seed check selected s n in
 tagged_produce_exit_guarded fuel canonical check table nl base invariant guard next log Q.
Lemma tagged_reconstruct_loop_exit_keeps fuel canonical check table nl selected s invariant guard n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(tagged_reconstruct_loop_exit fuel canonical check table nl selected s invariant guard n log Q)).
Proof.
 unfold tagged_reconstruct_loop_exit; destruct(loop_exit_seed check selected s n); apply tagged_produce_exit_guarded_keeps.
Qed.
Theorem tagged_reconstruct_loop_exit_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho selected s after invariant guard n private logical log Q final,
 heap_wf(freeze s) ->bounded_state n s ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 models(recursive_read_predicates canonical table nl)nl rho(havoc_exit_base check selected s)after ->
 havoc_heap_meaning selected(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem after)private ->subperm private(wperm after) ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]after invariant logical ->subperm logical(wperm after) ->disjoint logical private ->
 cevaluates rho after guard 0 ->(forall next,preserves_log(Q next)) ->
 tagged_reconstruct_loop_exit fuel canonical check table nl selected s invariant guard n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_post(recursive_read_predicates canonical table nl)nl rho n after Q.
Proof.
 intros Checker Canonical Solver Local Demand Declarations Coverage rho selected s after invariant guard n private logical log Q final
 Wf Bound Bi Bg Base Shape Subo Inv Subc D Guard Keep Run Valid.
 destruct(@exit_seed_realizes(recursive_read_predicates canonical table nl)nl rho check selected s n after private Wf Bound Base Shape Subo)
 as(rho1 & Agree & Le & Model & Wseed & Bseed & Heap).
 unfold tagged_reconstruct_loop_exit in Run; destruct(loop_exit_seed check selected s n)as[seed next]; cbn in Le,Model,Wseed,Bseed,Heap.
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1[]after invariant logical)as Inv1.
 { apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)nl rho1 rho[]after logical).
 - intros x H; apply Agree,Bi,H.
 - exact Inv. }
 assert(cevaluates rho1 after guard 0)as Guard1 by(eapply cevaluates_agree; [exact(bounded_agreement Bg Agree)|exact Guard]).
 apply(@program_post_weaken(recursive_read_predicates canonical table nl)nl rho rho1 n next after Q Agree Le).
 eapply tagged_produce_exit_guarded_sound; try eassumption;
 [exact(@below_mono n next _ Le Bi)|exact(@below_mono n next _ Le Bg)].
Qed.
