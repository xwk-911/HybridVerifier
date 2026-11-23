From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval ProductionBounds
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations
 ResourceProduction CheckedArgumentExposure PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples
 PartitionedSourceContractExamples PartitionedSourceReturn PartitionedSourceTemplateCall PartitionedSourceCall
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedSourceConsumeExamples TaggedSourceInstantiationExamples
 ReturnCall CallBounds TemplateCall WriteCPS MemoryFrame RefiningExplicitExamples.
From HybridQCP Require Import PartitionedSourceCallExamples PartitionedSourceProgramExamples PartitionedSourceProgram ProgramExec ProductionBounds Havoc LoopControl.
From HybridQCP Require Import TaggedSourceLoopEntry TaggedSourceLoopOutcome.
Import ListNotations.
Definition source_entry_attempt :=tagged_consume_loop_entry 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)select_private caller_cells source_consume_data(CAtom(EValue(Lit 1)))17[]
 (fun next out ll=>(state_boundb next out && Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition entry_zero_location v :=HVC 0(antecedent v)(vc_goal v).
Example source_entry_actual_log :source_entry_attempt=(true,map entry_zero_location partitioned_data_log).
Proof. reflexivity. Qed.
Theorem source_entry_actual_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd source_entry_attempt).
Proof.
 rewrite source_entry_actual_log; cbn[snd]; unfold log_valid; apply Forall_map.
 exact partitioned_data_log_valid.
Qed.
Definition source_zero_loop_attempt :=exec_tagged_loop_with 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)select_private(fun _=>true)(fun _=>false)select_private 98
 (fun s n log Q=>exec_partitioned_program 0 no_solver nested_exposure_table recursive_source_nl(fun _ _=>false)no_solver
 empty_write_updater remember_result source_program_specs 0 s(PCall 94 0[CAtom(EValue(Lit 1))]0 1)n log Q)
 caller_cells source_consume_data(CAtom(EValue(Lit 0)))17[](fun _ _ ll=>(true,ll)).
Example source_zero_loop_recovers_failed_body :fst source_zero_loop_attempt=true.
Proof. vm_compute; reflexivity. Qed.
Definition source_zero_loop_recovery :=HVC 98(freeze caller_cells)(loop_exit_goal(CAtom(EValue(Lit 0)))).
Example source_zero_loop_keeps_recovery :In source_zero_loop_recovery(snd source_zero_loop_attempt).
Proof. vm_compute; left; reflexivity. Qed.
Lemma source_zero_loop_recovery_valid :vc_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl source_zero_loop_recovery.
Proof. intros rho w Model; constructor; constructor. Qed.
