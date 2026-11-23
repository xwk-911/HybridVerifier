From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport
 ResourceRewrite ConsumeBounds SourceCall TaggedSourceTree BorrowedProgram BorrowedAccessWrite.
From HybridQCP Require Import BorrowedRewrite BorrowedTree BorrowedTreeSound BorrowedProgramFrameSound.
Import ListNotations.
Set Implicit Arguments.
Definition borrowed_rewrite_executor pred nl cert check code own_select :access_rewrite_executor :=
 fun loc lhs rhs select upd tags s n log Q=>
 exec_borrowed_rewrite pred nl cert check upd code loc own_select tags s lhs rhs(select s[]n)n log Q.
Lemma borrowed_rewrite_executor_keeps pred nl cert check code own_select loc lhs rhs select upd :
 access_tree_keeps(borrowed_rewrite_executor pred nl cert check code own_select loc lhs rhs select upd).
Proof. intros tags s n log Q Keep; apply exec_borrowed_rewrite_keeps,Keep. Qed.
Theorem borrowed_rewrite_tree_correct pred nl cert check code own_select impl pre post loc lhs rhs select upd :
 symcheck_sound check ->policy_sound pred cert ->rewrite_updater_scoped upd ->
 (forall s n,bounded_state n s ->below n(plan_vars(select s[]n))) ->
 borrowed_tree_correct pred nl impl pre post(TRewrite loc lhs rhs select upd)
 (borrowed_rewrite_executor pred nl cert check code own_select loc lhs rhs select upd).
Proof.
 intros Sound Policy Scoped Plans rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
 assert(after=w)by(inversion Actual; reflexivity); subst after; cbn[borrowed_tree_vars]in Vars; apply below_app in Vars as[L R].
 destruct(@exec_borrowed_rewrite_sound pred nl rho cert check upd code loc own_select tags s lhs rhs(select s[]n)n log Q final w owned borrowed
 Sound Policy Scoped Model Wf Bound L R(Plans s n Bound)Shape Access Keep Run Valid)as[Pre[Post Effect]].
 split; assumption.
Qed.
