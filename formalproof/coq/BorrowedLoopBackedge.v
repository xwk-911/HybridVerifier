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
Definition borrowed_check_backedge fuel canonical check table nl demand tags cert keep s invariant guard n log :=
 ceval Executing check s guard n log(fun answer=>
 consume_borrowed_source_exit fuel canonical table nl demand tags cert keep(checks_only s(output_state answer))[]invariant(next_symbol answer)0
 (output_log answer)(fun _ ll=>(true,ll))).
Lemma borrowed_check_backedge_keeps fuel canonical check table nl demand tags cert keep s invariant guard n log v :
 In v log ->In v(snd(borrowed_check_backedge fuel canonical check table nl demand tags cert keep s invariant guard n log)).
Proof.
 apply ceval_keeps_log; intros out vc Member; apply consume_borrowed_source_exit_keeps;
 [intros st ll u H; exact H|exact Member].
Qed.
Theorem borrowed_check_backedge_sound fuel canonical check table nl demand tags cert keep rho s w invariant guard n log final owned borrowed :
 symcheck_sound canonical ->symcheck_sound check ->models(recursive_read_predicates canonical table nl)nl rho s w ->
 heap_wf(freeze s) ->bounded_state n s ->below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 borrowed_check_backedge fuel canonical check table nl demand tags cert keep s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 (exists value,cevaluates rho w guard value) /\
 exists logical,subperm logical owned /\subperm logical(wperm w) /\disjoint logical borrowed /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm w))rho[]w invariant logical.
Proof.
 intros Canonical Sound Model Wf Bs Bi Bg Shape Access Run Valid.
 set(K:=fun answer=>consume_borrowed_source_exit fuel canonical table nl demand tags cert keep(checks_only s(output_state answer))[]invariant(next_symbol answer)0
 (output_log answer)(fun _ ll=>(true,ll))).
 assert(kont_keeps_log K)as Keep.
 { intros out vc Member; apply consume_borrowed_source_exit_keeps; [intros st ll u H; exact H|exact Member]. }
 destruct(@ceval_sound_wf guard(recursive_read_predicates canonical table nl)nl rho Executing check s w n log K final
 Sound Model Wf Bs Bg ltac:(discriminate)Keep Run Valid)
 as(rho1 & out & lf & Agree & Le & Bo & Bt & Mo & Wo & Guard & Next & Vf).
 assert(models(recursive_read_predicates canonical table nl)nl rho1(checks_only s(output_state out))w)as Original.
 { apply(@snapshot_agree(recursive_read_predicates canonical table nl)nl rho rho1(freeze s)w(bounded_agreement Bs Agree)); exact Model. }
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed)as Access1.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bs|exact Agree|exact Access]. }
 destruct(@borrowed_source_exit_separated fuel canonical table nl demand tags cert keep(checks_only s(output_state out))[]invariant(next_symbol out)0
 (output_log out)(fun _ ll=>(true,ll))lf rho1 w owned borrowed Original Access1 ltac:(intros st ll v H; exact H)Next Vf)
 as(logical & Inside & Sub & Apart & Inv).
 split; [exists(denote rho1(output_value out)); exact Guard|]. exists logical; split; [exact Inside|]. split; [exact Sub|]. split; [exact Apart|].
 apply(@read_source_agree invariant(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm w))rho rho1[]w logical(bounded_agreement Bi Agree)); exact Inv.
Qed.
