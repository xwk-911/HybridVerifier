From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume HeapWellFormed EvalWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import AssignmentCPS TaggedHeapPartition BorrowedAccessWrite.
From HybridQCP Require Import BorrowedWriteTags BorrowedWriteCPS BorrowedWriteBounds BorrowedAccessBounds.
From HybridQCP Require Import BorrowedSlotSearch BorrowedAssignment.
Definition exec_searched_assignment pred check upd code loc tags s lhs rhs T n log Q :=
 exec_tagged_assignment pred check upd code loc(owned_slot_selector check tags T)tags s lhs rhs T n log Q.
Theorem exec_searched_assignment_sound pred nl rho check upd code loc tags s w lhs rhs T n log Q final owned borrowed :
  symcheck_sound check -> predicates_local pred -> write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s ->tagged_access_model pred rho w tags owned borrowed ->below n(access_vars tags) ->
  below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) -> (forall out_tags next, preserves_log (Q out_tags next)) ->
  exec_searched_assignment pred check upd code loc tags s lhs rhs T n log Q = (true,final) -> log_valid pred nl final ->
  exists rho' next out w' local_log local_final out_tags,
    agrees_below n rho rho' /\ n <= next /\ assignment_executes rho w lhs rhs T w' /\
    models pred nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\tagged_access_model pred rho' w' out_tags owned borrowed /\below next(access_vars out_tags) /\
    Q out_tags next out local_log = (true,local_final) /\ log_valid pred nl local_log /\ log_valid pred nl local_final.
Proof.
 intros Sound Local Update Scope Model Wf Bound Access TagsBound Lhs Rhs Keep Run Valid.
 eapply exec_tagged_assignment_sound; eassumption.
Qed.
