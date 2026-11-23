From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import AssignmentCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedAccessBounds.
From HybridQCP Require Import Assertions QuantifiedAssertions QuantifiedSupport MixedAssertions ReadSourceAssertions
 ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage.
From HybridQCP Require Import EvaluationHeapSound BorrowedPreparedWrite.
From HybridQCP Require Import BorrowedPreparedAssignment.
From HybridQCP Require Import BorrowedHeapRestore.
From HybridQCP Require Import ProgramExec.
From HybridQCP Require Import BorrowedProgram BorrowedRestoredAssignment.
Definition prepared_access_assignment fuel pred check table upd code :access_assignment_executor :=
 fun loc lhs rhs T tags s n log Q=>exec_restored_assignment fuel pred check table upd code loc tags s lhs rhs T n log Q.
Lemma prepared_access_assignment_keeps fuel pred check table upd code :
 access_assignment_keeps(prepared_access_assignment fuel pred check table upd code).
Proof. intros loc lhs rhs T tags s n log Q Keep; apply exec_restored_assignment_keeps,Keep. Qed.
Theorem prepared_access_assignment_post fuel canonical_check check table nl demand checker upd code loc tags s w lhs rhs T n log Q final rho owned borrowed after :
 checker_sound(recursive_read_predicates canonical_check table nl)nl checker ->symcheck_sound canonical_check ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical_check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical_check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 write_updater_sound(recursive_read_predicates canonical_check table nl)nl upd ->write_updater_scoped upd ->
 models(recursive_read_predicates canonical_check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical_check table nl)rho w tags owned borrowed ->
 below n(lvalue_vars lhs) ->below n(cexpr_vars rhs) ->(forall tags next,preserves_log(Q tags next)) ->
 exec_restored_assignment fuel(recursive_read_predicates canonical_check table nl)check table upd code loc tags s lhs rhs T n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical_check table nl)nl final ->
 assignment_executes rho w lhs rhs T after ->
 access_program_post(recursive_read_predicates canonical_check table nl)nl rho n after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scope Model Wf Bound Shape Access Lhs Rhs Keep Run Valid Actual.
 destruct(@exec_restored_assignment_sound fuel canonical_check check table nl demand checker upd code loc tags s w lhs rhs T n log Q final rho owned borrowed
 Checker Canonical Sound Local Demand Accepted Coverage Update Scope Model Wf Bound Shape Access Lhs Rhs Keep Run Valid)
 as(rho' & next & out & after1 & ll & lf & out_tags & Agree & Le & Assigned & Mout & Wout & Bout & Aout & TagsBound & ShapeOut & End & Vl & Vf).
 assert(after1=after)by(eapply assignment_deterministic; eassumption); subst after1.
 exists rho',next,out,out_tags,owned,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact Mout|].
 split; [exact Wout|]. split; [exact Bout|]. split; [exact ShapeOut|]. split; [exact Aout|]. split; [exact End|]. split; assumption.
Qed.

From HybridQCP Require Import BorrowedProgramSound.
Theorem prepared_access_assignment_correct fuel canonical_check check table nl demand checker upd code impl specs :
 checker_sound(recursive_read_predicates canonical_check table nl)nl checker ->symcheck_sound canonical_check ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical_check table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical_check table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 write_updater_sound(recursive_read_predicates canonical_check table nl)nl upd ->write_updater_scoped upd ->
 forall loc lhs rhs T,access_leaf_correct(recursive_read_predicates canonical_check table nl)nl impl specs(PAssign loc lhs rhs T)
 (prepared_access_assignment fuel(recursive_read_predicates canonical_check table nl)check table upd code loc lhs rhs T).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scope loc lhs rhs T rho w after tags s n log Q final owned borrowed
 Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 cbn[program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
 inversion Actual; subst.
 eapply prepared_access_assignment_post; eassumption.
Qed.
