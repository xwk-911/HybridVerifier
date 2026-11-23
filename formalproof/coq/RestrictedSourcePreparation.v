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
Import ListNotations.
Set Implicit Arguments.
(* Original well-formed rule: restart from the original resource state,
   carrying only the first production's path conditions and fresh supply. *)
From HybridQCP Require Import TaggedSourceWellFormed SourceValueReadTrace SeparatedSourceExit.
From HybridQCP Require Import SourceTraceRestriction.
Theorem well_formed_tagged_source_restricted_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w env f n logical private reads frame loc log Q final,
 models(recursive_read_predicates canonical table nl)nl rho s(world_without_permission w frame) ->heap_wf(freeze s) ->bounded_state n s ->
 below n(terms_vars env) ->below n(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm(world_without_permission w frame)))rho(map(denote rho)env)w f logical reads ->
 Forall(fun a=>~frame a)reads ->disjoint logical frame ->disjoint private frame ->
 heap_meaning(recursive_read_predicates canonical table nl)rho(h(freeze s))(wmem w)private ->subperm private(wperm w) ->
 subperm logical(wperm w) ->disjoint logical private ->
 (forall next,preserves_log(Q next)) ->
 well_formed_tagged_source fuel canonical check table nl s env f n loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out ll lf,agrees_below n rho rho' /\n<=next /\bounded_state next out /\
 models(recursive_read_predicates canonical table nl)nl rho' out(world_without_permission w frame) /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Declarations Coverage rho s w env f n logical private reads frame loc log Q final
 Model Wf Bs Be Bf Trace Away LogicalAway PrivateAway Heap Subo Subc D Keep Run Valid.
 destruct(@source_meaning_restricted_from_trace f(recursive_read_predicates canonical table nl)nl demand rho(map(denote rho)env)w logical reads frame
 (@recursive_read_predicates_local canonical table nl Local)Demand Trace Away Subc LogicalAway)as[Meaning SubLogical].
 eapply(@well_formed_tagged_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Declarations Coverage
 rho s(world_without_permission w frame)env f n logical private loc log Q final);
 try eassumption.
 intros a Own; split; [apply Subo,Own|exact(PrivateAway a Own)].
Qed.
