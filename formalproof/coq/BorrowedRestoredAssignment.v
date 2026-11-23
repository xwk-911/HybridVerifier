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
Definition exec_restored_assignment fuel pred check table upd code loc tags s lhs rhs T n log
 (Q:tagged_resources->nat->continuation) :=
 exec_prepared_assignment fuel pred check table upd code loc tags s lhs rhs T n log
 (fun out_tags next out ll=>Q out_tags next(restore_access_heap out_tags out)ll).
Lemma exec_restored_assignment_keeps fuel pred check table upd code loc tags s lhs rhs T n log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_restored_assignment fuel pred check table upd code loc tags s lhs rhs T n log Q)).
Proof. intros Keep; apply exec_prepared_assignment_keeps; intros out_tags next out ll; apply Keep. Qed.
Theorem exec_restored_assignment_sound fuel canonical_check check table nl demand checker upd code loc tags s w lhs rhs T n log Q final rho owned borrowed :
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
 exists rho' next out after ll lf out_tags,
 agrees_below n rho rho' /\n<=next /\assignment_executes rho w lhs rhs T after /\
 models(recursive_read_predicates canonical_check table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates canonical_check table nl)rho' after out_tags owned borrowed /\below next(access_vars out_tags) /\
 map snd out_tags=h(freeze out) /\
 Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical_check table nl)nl ll /\log_valid(recursive_read_predicates canonical_check table nl)nl lf.
Proof.
 intros Checker CanonicalSound Sound Local Demand Accepted Coverage Update Scope Model Wf Bs Shape Access Bl Br Keep Run Valid.
 destruct(@exec_prepared_assignment_sound fuel canonical_check check table nl demand checker upd code loc tags s w lhs rhs T n log
 (fun out_tags next out ll=>Q out_tags next(restore_access_heap out_tags out)ll)final rho owned borrowed
 Checker CanonicalSound Sound Local Demand Accepted Coverage Update Scope Model Wf Bs Shape Access Bl Br
 ltac:(intros out_tags next out ll; apply Keep)Run Valid)
 as(rho' & next & out & after & ll & lf & out_tags & Agree & Le & Exec & Mout & Wout & Bout & Aout & Tout & End & Vl & Vf).
 exists rho',next,(restore_access_heap out_tags out),after,ll,lf,out_tags.
 split; [exact Agree|]. split; [exact Le|]. split; [exact Exec|]. split.
 - eapply restore_access_heap_models; eassumption.
 - split; [apply restore_access_heap_wf,Wout|]. split; [apply restore_access_heap_bounded; assumption|].
   split; [exact Aout|]. split; [exact Tout|]. split; [reflexivity|]. split; [exact End|]. split; assumption.
Qed.
