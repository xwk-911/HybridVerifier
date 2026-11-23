From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval ProductionBounds
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations
 ResourceProduction CheckedArgumentExposure PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples
 PartitionedSourceContractExamples PartitionedSourceReturn PartitionedSourceTemplateCall PartitionedSourceCall
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedSourceConsumeExamples TaggedSourceInstantiationExamples
 ReturnCall CallBounds TemplateCall WriteCPS MemoryFrame RefiningExplicitExamples.
From HybridQCP Require Import PartitionedSourceCallExamples PartitionedSourceProgram PartitionedSourceFunction ProgramExec AssignmentCPS CallArguments.
Import ListNotations.
Definition source_program_specs :partitioned_specification_table :=fun _=>
 PartitionedFunctionSpec parameter_data returned_cell(fun _ _ _=>select_private)(fun _=>true)(fun _ _ a=>a=2).
Definition source_call_then_branch :=PSeq(PCall 94 0[CAtom(EValue(Lit 1))]0 1)
 (PIf(CAtom(EValue(Lit 1)))PSkip PSkip).
Definition source_program_attempt :=exec_partitioned_program 0 no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)no_solver empty_write_updater remember_result source_program_specs 0 source_call_state source_call_then_branch 17[]
 (fun next out ll=>(state_boundb next out && Nat.eqb(length(eta(freeze out)))1,ll)).
Example source_program_runs_actual :source_program_attempt=(true,source_call_log).
Proof. reflexivity. Qed.
Example source_program_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd source_program_attempt).
Proof. exact source_call_log_valid. Qed.
Definition two_results :function_semantics :=fun fn values before value after=>
 fn=0 /\values=[1] /\before=source_call_world /\(value=11 \/value=12) /\after=source_call_middle.
Lemma source_program_concrete_result rho value :value=11 \/value=12 ->
 program_runs two_results rho source_call_world source_call_then_branch(written_world source_call_middle 2 1 value).
Proof.
 intro Choice; eapply PR_seq.
 - eapply PR_call with(values:=[1])(address:=2)(result:=value)(middle:=source_call_middle).
   + constructor; [constructor; constructor|constructor].
   + reflexivity.
   + repeat split; try reflexivity; exact Choice.
   + econstructor; [right; reflexivity|discriminate|reflexivity].
 - eapply PR_if_true with(v:=1); [constructor; constructor|discriminate|constructor].
Qed.
Example source_program_has_distinct_results rho :
 program_runs two_results rho source_call_world source_call_then_branch(written_world source_call_middle 2 1 11) /\
 program_runs two_results rho source_call_world source_call_then_branch(written_world source_call_middle 2 1 12) /\
 written_world source_call_middle 2 1 11<>written_world source_call_middle 2 1 12.
Proof.
 split; [apply source_program_concrete_result; auto|]; split; [apply source_program_concrete_result; auto|].
 intro E; pose proof(f_equal(fun w=>wmem w 2)E)as Bad; discriminate.
Qed.
Example source_program_missing_target :exec_partitioned_program 0 no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)no_solver empty_write_updater remember_result source_program_specs 0 caller_cells source_call_then_branch 17[]
 (fun _ _ ll=>(true,ll))=(false,[]).
Proof. reflexivity. Qed.
