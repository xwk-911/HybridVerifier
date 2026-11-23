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
From HybridQCP Require Import BorrowedProgramAssignment BorrowedRestoredAssignment WriteCPS.
From HybridQCP Require Import BorrowedSourceProgramSound BorrowedProgramCall.
Definition borrowed_access_call demand fuel canonical check table nl cert keep select upd code pre post :access_call_executor :=
 fun loc fn es x T tags s n log Q=>exec_borrowed_source_call demand fuel canonical check table nl cert keep(select fn)upd code tags s loc fn es x T(pre fn)(post fn)n log Q.
Lemma borrowed_access_call_keeps demand fuel canonical check table nl cert keep select upd code pre post :
 access_call_keeps(borrowed_access_call demand fuel canonical check table nl cert keep select upd code pre post).
Proof. intros loc fn es x T tags s n log Q Keep; apply exec_borrowed_source_call_keeps,Keep. Qed.
Definition exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post :=
 exec_access_program check
 (prepared_access_assignment fuel(recursive_read_predicates canonical table nl)check table write_update code)
 (borrowed_access_call demand fuel canonical check table nl cert keep select call_update code pre post).
Theorem exec_borrowed_program_preserves fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall impl pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,borrowed_source_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn(pre fn)(post fn)) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 forall p rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_borrowed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_runs impl rho w p after ->
 access_program_post(recursive_read_predicates canonical table nl)nl rho n after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post cert keep select write_update call_update code Policy Contracts WriteUpdate WriteScope CallUpdate CallScope.
 apply exec_source_access_program_preserves.
 - exact Sound.
 - apply prepared_access_assignment_keeps.
 - apply borrowed_access_call_keeps.
 - intros loc lhs rhs T rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
   inversion Actual; subst.
   eapply prepared_access_assignment_post; eassumption.
 - intros loc fn es x T rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Specs]; apply below_app in Specs as[Pre Post].
   exact(@exec_borrowed_source_call_post fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s w loc fn es x T n(pre fn)(post fn)cert keep(select fn)call_update code impl tags owned borrowed log Q final after
 Policy(Contracts fn)CallUpdate CallScope Model Wf Bound Expr Pre Post Shape Access Keep Run Valid Actual).
Qed.
