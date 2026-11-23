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
From HybridQCP Require Import BorrowedSourceProduction BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedProgram HybridCallBoundary.
From HybridQCP Require Import BorrowedLoopGuard BorrowedLoopBackedge BorrowedTree BorrowedProgramFrameSound.
From HybridQCP Require Import BorrowedWellFormedGuard.

Definition borrowed_check_loop_body demand fuel canonical check table nl cert keep(run:access_tree_executor)tags s invariant guard n log :=
 borrowed_well_formed_guarded fuel canonical check table nl tags s invariant guard n log(fun out_tags next out ll=>
 run out_tags out next ll(fun after_tags last after logs=>
 borrowed_check_backedge fuel canonical check table nl demand after_tags cert keep after invariant guard last logs)).
Lemma borrowed_check_loop_body_keeps demand fuel canonical check table nl cert keep run tags s invariant guard n log :
 access_tree_keeps run ->forall v,In v log ->In v(snd(borrowed_check_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log)).
Proof.
 intros RunKeep; apply borrowed_well_formed_guarded_keeps; intros ts next st ll.
 apply RunKeep; intros after_tags last after logs; apply borrowed_check_backedge_keeps.
Qed.
Theorem borrowed_check_loop_body_sound fuel canonical check table nl demand checker :

 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall cert keep run (runs:valuation->world->world->Prop) vars,
 access_tree_keeps run ->
 (forall rho rho' w after,agree_on vars rho rho' ->runs rho w after ->runs rho' w after) ->
 (forall rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 runs rho w after ->framed_access_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q) ->
 forall rho tags s w invariant guard value n remaining borrowed logical log final after,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags remaining borrowed ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 cevaluates rho w guard value ->value<>0 ->
 borrowed_check_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->runs rho w after ->
 protected_call_effect w borrowed after /\(exists result,cevaluates rho after guard result) /\
 exists returned,subperm returned(wperm after) /\disjoint returned borrowed /\
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm after))rho[]after invariant returned.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage cert keep run runs vars RunKeep RunAgree RunSound
 rho tags s w invariant guard value n remaining borrowed logical log final after Model Wf Bound InvVars GuardVars BodyVars Shape Access Inv Sub Apart Eval Nonzero Checked Valid Actual.
 set(Back:=fun after_tags last after logs=>borrowed_check_backedge fuel canonical check table nl demand after_tags cert keep after invariant guard last logs).
 assert(forall ts next,preserves_log(Back ts next))as BackKeep by(intros ts next st ll; apply borrowed_check_backedge_keeps).
 destruct(@borrowed_well_formed_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho tags s w invariant guard value n remaining borrowed logical log(fun ts next st ll=>run ts st next ll Back)final
 Model Wf Bound InvVars GuardVars Shape Access Inv Sub Apart Eval Nonzero
 ltac:(intros ts next st ll; apply RunKeep,BackKeep)Checked Valid)
 as(rho1 & next & entry & entry_tags & entry_owned & ll & lf & A1 & Le1 & B1 & M1 & W1 & Sh1 & Ac1 & BodyRun & Vl1 & Vf1).
 assert(runs rho1 w after)as Actual1 by(eapply RunAgree; [exact(bounded_agreement BodyVars A1)|exact Actual]).
 destruct(RunSound rho1 w after entry_tags entry next ll Back lf entry_owned borrowed M1 W1 B1(@below_mono n next _ Le1 BodyVars)Sh1 Ac1 BackKeep BodyRun Vf1 Actual1)as[Post Effect].
 destruct Post as(rho2 & last & out & out_tags & owned & logs & done & A2 & Le2 & M2 & W2 & B2 & Sh2 & Ac2 & BackRun & Vl2 & Vf2).
 assert(agrees_below n rho rho2)as Agree by(intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt)).
 destruct(@borrowed_check_backedge_sound fuel canonical check table nl demand out_tags cert keep rho2 out after invariant guard last logs done owned borrowed
 Canonical Sound M2 W2 B2(@below_mono n last _ ltac:(lia)InvVars)(@below_mono n last _ ltac:(lia)GuardVars)Sh2 Ac2 BackRun Vf2)
 as[[result Guard][returned[Inside[SubReturned[Separate Meaning]]]]].
 split; [exact Effect|]. split.
 - exists result; eapply cevaluates_agree; [|exact Guard]. intros z H; apply Agree,GuardVars,H.
 - exists returned; split; [exact SubReturned|]. split; [exact Separate|].
   apply(@read_source_agree invariant _ _ rho rho2[]after returned(bounded_agreement InvVars Agree)); exact Meaning.
Qed.
