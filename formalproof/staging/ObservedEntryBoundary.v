From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume QuantifiedAssertions QuantifiedSupport
 ProductionBinders BranchCPS Expressions ConditionalEval AssignmentCPS WriteCPS GroundChecker PredicatePrecision ReadSourceAssertions ReadPredicateDeclarations
 RecursiveReadPredicates ReadPredicateExamples RefiningLoadExamples BorrowedReadFrameBoundary TaggedHeapPartition TaggedReadPartition
 BorrowedSourceCallSound TemplateCall HybridCallBoundary MemoryFrame BorrowedSourceProduction BorrowedRestoredAssignment BorrowedReturnPost ScopeExitCPS BorrowedAccessWrite.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedEntryBoundary.
From HybridQCPWork Require Import ObservedSourceProduction.
Definition observed_boundary_read:=produce_observed_source 1 ground_checker ground_checker boundary_table boundary_nl[]boundary_context[]borrowed_read_body 0 0[]
 (fun tags _ _ log=>(negb(existsb fst tags),log)).
Example observed_boundary_shared_read :fst observed_boundary_read=true.
Proof. vm_compute; reflexivity. Qed.
Definition observed_boundary_write:=produce_observed_source 1 ground_checker ground_checker boundary_table boundary_nl[]boundary_context[]borrowed_read_body 0 0[]boundary_write.
Example observed_boundary_private_write_rejected :fst observed_boundary_write=false.
Proof. vm_compute; reflexivity. Qed.
Lemma observed_boundary_shared_log_valid :
 log_valid(recursive_read_predicates ground_checker boundary_table boundary_nl)boundary_nl(snd observed_boundary_read).
Proof.
 assert(incl(snd observed_boundary_read)(snd boundary_pipeline))as Sub.
 { vm_compute; intros v[Eq|Impossible]; [subst v; auto|contradiction]. }
 unfold log_valid; apply Forall_forall; intros v Member.
 eapply Forall_forall; [exact boundary_pipeline_log_valid|apply Sub,Member].
Qed.

From HybridQCPWork Require Import ObservedRequireEntry.
Definition observed_real_entry_read:=prepare_observed_require 1 ground_checker ground_checker boundary_table boundary_nl[][]borrowed_read_body 0 0[]
 (fun tags _ _ log=>(negb(existsb fst tags),log)).
Example observed_real_entry_keeps_shared_read :fst observed_real_entry_read=true.
Proof. vm_compute; reflexivity. Qed.
Definition observed_real_entry_write:=prepare_observed_require 1 ground_checker ground_checker boundary_table boundary_nl[][]borrowed_read_body 0 0[]boundary_write.
Example observed_real_entry_rejects_private_write :fst observed_real_entry_write=false.
Proof. vm_compute; reflexivity. Qed.
