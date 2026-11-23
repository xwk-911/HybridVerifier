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
From HybridQCP Require Import BorrowedSourceExit BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedLoopBackedge ObservedReadPartition.
Theorem observed_check_backedge_sound fuel canonical check table nl demand tags cert keep rho s w invariant guard n log final owned borrowed :
 symcheck_sound canonical ->symcheck_sound check ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 heap_wf(freeze s) ->bounded_state n s ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 borrowed_check_backedge fuel canonical check table nl demand tags cert keep s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists value,cevaluates rho w guard value) /\
 exists logical,subperm logical owned /\subperm logical(wperm w) /\disjoint logical borrowed /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm w))rho[]w invariant logical.
Proof.
 intros Canonical Sound Model Wf Bs Bi Bg Shape[seen[Access[Apart Sub]]]Run Valid.
 destruct(@borrowed_check_backedge_sound fuel canonical check table nl demand tags cert keep rho s w invariant guard n log final owned seen
 Canonical Sound Model Wf Bs Bi Bg Shape Access Run Valid)as[Guard[logical[Inside[Included[Separate Meaning]]]]].
 split; [exact Guard|]. exists logical; split; [exact Inside|]. split; [exact Included|]. split.
 - intros x Own; apply Apart,Inside,Own.
 - exact Meaning.
Qed.
