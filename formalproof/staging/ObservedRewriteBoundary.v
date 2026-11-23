From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ProductionBounds ConsumeBounds WriteBounds
 MemoryFrame ProgramExec HybridContracts ResourceRewrite TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds BorrowedHeapRestore BorrowedProgram HybridCallBoundary.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedRewrite ObservedReadPartition ObservedProgramFrameSound.
From HybridQCP Require Import RefiningLoadExamples BorrowedReadFrameBoundary.
From HybridQCPWork Require Import ObservedRewrite.
Definition rewrite_boundary_delta:=[Storage(Cell(Lit 1)0(Some(Lit 7)))].
Lemma rewrite_boundary_heap pred rho :heap_meaning pred rho rewrite_boundary_delta(wmem initialized_unknown_world)borrowed_cell_frame.
Proof.
 exists borrowed_cell_frame,(fun _=>False); split; [intros a H F; contradiction|]. split; [intro a; tauto|]. split.
 - split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
 - intros a F; contradiction.
Qed.
Lemma rewrite_old_goal_does_not_check_implicit_private pred rho :
 rewrite_owned_goal pred[]rewrite_boundary_delta rho initialized_unknown_world.
Proof.
 intros borrowed Empty; exists borrowed_cell_frame; split; [apply rewrite_boundary_heap|]. split.
 - intros a Own Borrow; exact(Empty a Borrow).
 - intros a[Own|Borrow]; [exact Own|exfalso; exact(Empty a Borrow)].
Qed.
Lemma rewrite_subowned_goal_rejects_implicit_private pred rho :
 ~rewrite_subowned_goal pred[]rewrite_boundary_delta rho initialized_unknown_world.
Proof.
 intro Goal; destruct(Goal(fun _=>False)(fun _=>False))as[owned[Heap Included]].
 - split; [intros a F; contradiction|]. split; [intros a F; contradiction|]. split; [intros a F; contradiction|intros a[F|F]; contradiction].
 - destruct Heap as[cell[rest[D[J[[N[V Foot]]Tail]]]]].
   apply(Included 1); apply(J 1); left; apply(Foot 1); reflexivity.
Qed.
Lemma rewrite_subowned_goal_preserves_arbitrary_predicate_witness pred tags rho w :
 rewrite_subowned_goal pred tags(partition_side true tags)rho w.
Proof. intros owned seen Access; exists owned; split; [exact(proj1 Access)|intros a Own; exact Own]. Qed.
