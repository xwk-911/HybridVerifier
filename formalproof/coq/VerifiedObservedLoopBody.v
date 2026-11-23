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
From HybridQCP Require Import BorrowedWellFormedGuard ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import ObservedWellFormedGuard ObservedLoopBackedge.

From HybridQCP Require Import HybridEffects ObservedLoopBody.
Theorem observed_check_loop_body_effects fuel canonical check table nl demand checker :

 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall cert keep run (runs:valuation->world->world->Prop) vars
 (effects:valuation->world->world->list memory_event->Prop),
 (forall rho rho' before after events,agree_on vars rho rho' ->effects rho before after events ->effects rho' before after events) ->
 access_tree_keeps run ->
 (forall rho rho' w after,agree_on vars rho rho' ->runs rho w after ->runs rho' w after) ->
 (forall rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n vars ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid(recursive_read_predicates canonical table nl)nl final ->
 runs rho w after ->exists events,effects rho w after events) ->
 forall rho tags s w invariant guard value n remaining borrowed protected logical log final after,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(read_formula_vars invariant) ->below n(cexpr_vars guard) ->below n vars ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags remaining borrowed ->
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho[]w invariant logical ->subperm logical(wperm w) ->disjoint logical(union_perm remaining borrowed) ->
 disjoint logical protected ->disjoint remaining protected ->subperm protected(wperm w) ->
 cevaluates rho w guard value ->value<>0 ->
 observed_check_loop_body demand fuel canonical check table nl cert keep run tags s invariant guard n log=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->runs rho w after ->
 exists events,effects rho w after events.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage cert keep run runs vars effects EffectsAgree RunKeep RunAgree RunEffects
 rho tags s w invariant guard value n remaining borrowed protected logical log final after Model Wf Bound InvVars GuardVars BodyVars Shape Access Inv Sub Apart LogicalProtected OwnedProtected ProtectedSub Eval Nonzero Checked Valid Actual.
 set(Back:=fun after_tags last after logs=>borrowed_check_backedge fuel canonical check table nl demand after_tags cert keep after invariant guard last logs).
 assert(forall ts next,preserves_log(Back ts next))as BackKeep by(intros ts next st ll; apply borrowed_check_backedge_keeps).
 destruct(@observed_well_formed_guarded_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho tags s w invariant guard value n remaining borrowed logical log(fun ts next st ll=>run ts st next ll Back)final
 Model Wf Bound InvVars GuardVars Shape Access Inv Sub Apart Eval Nonzero
 ltac:(intros ts next st ll; apply RunKeep,BackKeep)Checked Valid)
 as(rho1 & next & entry & entry_tags & entry_seen & ll & lf & A1 & Le1 & B1 & M1 & W1 & Sh1 & Ac1 & BodyRun & Vl1 & Vf1).
 assert(observed_access_model(recursive_read_predicates canonical table nl)rho1 w entry_tags(union_perm logical remaining)protected)as EntryAccess.
 { exists entry_seen; split; [exact Ac1|]. split; [intros x[L|O]; [apply LogicalProtected,L|apply OwnedProtected,O]|exact ProtectedSub]. }
 assert(runs rho1 w after)as Actual1 by(eapply RunAgree; [exact(bounded_agreement BodyVars A1)|exact Actual]).
 destruct(RunEffects rho1 w after entry_tags entry next ll Back lf(union_perm logical remaining)protected M1 W1 B1(@below_mono n next _ Le1 BodyVars)Sh1 EntryAccess BackKeep BodyRun Vf1 Actual1)as[events E].
 exists events; eapply EffectsAgree; [|exact E]. intros z H; apply A1,BodyVars,H.
Qed.
