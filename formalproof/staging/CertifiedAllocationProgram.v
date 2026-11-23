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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume MemoryFrame WriteBounds HybridCallBoundary PartitionedTaggedSource.
From HybridQCP Require Import BorrowedSourceProduction.
From HybridQCP Require Import ReturnCall TemplateCall CallBounds Expressions.
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite.
From HybridQCP Require Import FreshCall.
From HybridQCP Require Import BorrowedSourceReturnCall.
From HybridQCP Require Import CallArguments SupportedSourceExit ConditionalEval.
From HybridQCP Require Import BorrowedArguments BorrowedFreshSourceCall.
From HybridQCP Require Import BorrowedSourceCallEntry.
From HybridQCP Require Import BorrowedSourceCallSound.
From HybridQCP Require Import ProgramExec BorrowedProgram.
From HybridQCP Require Import BorrowedSourceCallFrame.
From HybridQCP Require Import BorrowedProgramAssignment BorrowedSourceProgramSound WriteCPS.
From HybridQCP Require Import ObservedSupportedCallFrame SupportedObservedSourceCall.
From HybridQCP Require Import ObservedReadPartition ObservedSourceCall ObservedAssignmentFrame ObservedProgramFrameSound.
From HybridQCP Require Import SupportedObservedProgram.
From HybridQCP Require Import ObservedContractValuation ScopedObservedSourceCall ScopedObservedProgramFrame.
From HybridQCP Require Import FiniteMixedCalls.
From HybridQCP Require Import AllocatorObservedSourceCall ScopedAllocatorObservedSourceCall CertifiedAllocationRegions.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall ScopedCertifiedAllocationSourceCall.
Definition certified_allocation_access_call demand fuel canonical check table nl cert keep select upd code pre post allocation regions primitive :access_call_executor :=
 fun loc fn es x T tags s n log Q=>exec_certified_allocation_source_call demand fuel canonical check table nl cert keep(select fn)upd code tags s loc fn es x T(pre fn)(post fn)n(allocation fn)(regions fn)(primitive fn) log Q.
Lemma certified_allocation_access_call_keeps demand fuel canonical check table nl cert keep select upd code pre post allocation regions primitive :
 access_call_keeps(certified_allocation_access_call demand fuel canonical check table nl cert keep select upd code pre post allocation regions primitive).
Proof. intros loc fn es x T tags s n log Q Keep; apply exec_certified_allocation_source_call_keeps,Keep. Qed.
Definition exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive :=
 exec_access_program check
 (prepared_access_assignment fuel(recursive_read_predicates canonical table nl)check table write_update code)
 (certified_allocation_access_call demand fuel canonical check table nl cert keep select call_update code pre post allocation regions primitive).
Theorem exec_scoped_certified_allocation_program_frame_preserves fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall impl pre post allocation regions primitive cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn values initial value returned,primitive fn=true ->impl fn values initial value returned ->allocator_effect(allocation fn)initial value returned) ->
 (forall fn context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions fn context args next))) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 forall p rho w after tags s n log Q final owned borrowed,
 observed_contract_context(recursive_read_predicates canonical table nl)nl demand impl pre post rho(source_access_program_vars pre post p) ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_program demand fuel canonical check table nl cert keep select write_update call_update code pre post allocation regions primitive tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_runs impl rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post allocation regions primitive cert keep select write_update call_update code Policy Allocator RegionScope WriteUpdate WriteScope CallUpdate CallScope.
 apply exec_scoped_observed_access_program_preserves with(demand:=demand).
 - exact Sound.
 - apply prepared_access_assignment_keeps.
 - apply certified_allocation_access_call_keeps.
 - intros loc lhs rhs T rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
   inversion Actual; subst.
   destruct(@exec_observed_assignment_sound fuel canonical check table nl demand checker write_update code loc tags s w lhs rhs T n log Q final rho owned borrowed
   Checker Canonical Sound Local Demand Accepted Coverage WriteUpdate WriteScope Model Wf Bound Shape Access Lhs Rhs Keep Run Valid)
   as(rho1 & next & out & after1 & ll & lf & out_tags & Agree & Le & Exec & M & W & B & Ac & Tb & Sh & End & Vl & Vf & Effect).
   assert(after1=after)by(eapply assignment_deterministic; eassumption); subst after1.
   split; [|exact Effect]. exists rho1,next,out,out_tags,owned,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact End|]. split; assumption.
 - intros loc fn es x T rho w after tags s n log Q final owned borrowed Contracts Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Specs]; apply below_app in Specs as[Pre Post].
   exact(@exec_certified_allocation_source_call_at_frame_post fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s w loc fn es x T n(pre fn)(post fn)(allocation fn)(regions fn)(primitive fn) cert keep(select fn)call_update code impl tags owned borrowed log Q final after
 Policy(Allocator fn)(RegionScope fn)ltac:(apply Contracts; intros z H; cbn; apply in_or_app; right; exact H)CallUpdate CallScope Model Wf Bound Expr Pre Post Shape Access Keep Run Valid Actual).
Qed.
