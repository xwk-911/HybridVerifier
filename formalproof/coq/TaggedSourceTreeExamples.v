From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval ProductionBounds
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations
 ResourceProduction CheckedArgumentExposure PartitionedTaggedSource PartitionedTaggedCall PartitionedTaggedSourceExamples
 PartitionedSourceContractExamples PartitionedSourceReturn PartitionedSourceTemplateCall PartitionedSourceCall
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedSourceConsumeExamples TaggedSourceInstantiationExamples
 ReturnCall CallBounds TemplateCall WriteCPS MemoryFrame RefiningExplicitExamples.
From HybridQCP Require Import PartitionedSourceCallExamples PartitionedSourceProgramExamples PartitionedSourceProgram ProgramExec ProductionBounds Havoc LoopControl.
From HybridQCP Require Import TaggedSourceLoopEntry TaggedSourceLoopOutcome.
From HybridQCP Require Import TaggedSourceLoopEntryExamples DeclarationCPS ScopeExitCPS MixedTree.
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeErasure TaggedSourceTreeFunction.
Import ListNotations.
Definition source_tree_config :tagged_loop_configuration :=fun _ _=>TaggedLoopOptions select_private(fun _=>true)(fun _=>false)select_private.
Definition source_tree_loop guard :=TWhile 98 source_consume_data guard(TProgram(PCall 94 0[CAtom(EValue(Lit 1))]0 1)).
Definition source_tree_zero :=TSequence(TProgram PSkip)(source_tree_loop(CAtom(EValue(Lit 0)))).
Definition source_tree_attempt body :=exec_tagged_tree 0 no_solver nested_exposure_table recursive_source_nl(fun _ _=>false)no_solver
 empty_write_updater remember_result empty_declaration_updater empty_leave_updater source_program_specs 0 source_tree_config caller_cells body 17[]
 (fun _ _ ll=>(true,ll)).
Example source_tree_zero_matches_loop :source_tree_attempt source_tree_zero=source_zero_loop_attempt.
Proof.
 unfold source_tree_attempt,source_tree_zero,source_tree_loop,source_zero_loop_attempt.
 cbn[exec_tagged_tree exec_partitioned_program]; reflexivity.
Qed.
Theorem source_tree_zero_has_concrete_run impl rho :tagged_tree_runs impl rho explicit_world source_tree_zero explicit_world.
Proof. eapply TR_sequence; [constructor; constructor|]; constructor; constructor; constructor. Qed.
Theorem source_tree_zero_uses_existing_execution impl rho :mixed_tree_runs impl rho explicit_world(erase_tagged_tree source_tree_zero)explicit_world.
Proof. apply tagged_run_erases,source_tree_zero_has_concrete_run. Qed.
Definition source_tree_two_zero :=TSequence(source_tree_loop(CAtom(EValue(Lit 0))))(source_tree_loop(CAtom(EValue(Lit 0)))).
Example source_tree_two_zero_runs :fst(source_tree_attempt source_tree_two_zero)=true.
Proof. vm_compute; reflexivity. Qed.
Example source_tree_two_recoveries :count_occ Nat.eq_dec(map location(snd(source_tree_attempt source_tree_two_zero)))98=2.
Proof. vm_compute; reflexivity. Qed.
Definition source_tree_true :=source_tree_loop(CAtom(EValue(Lit 1))).
Definition source_tree_true_recovery :=HVC 98(freeze caller_cells)(loop_exit_goal(CAtom(EValue(Lit 1)))).
Example source_tree_true_emits_recovery :fst(source_tree_attempt source_tree_true)=true /\
 In source_tree_true_recovery(snd(source_tree_attempt source_tree_true)).
Proof. split; vm_compute; [reflexivity|left; reflexivity]. Qed.
Theorem source_tree_true_not_accepted :~log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd(source_tree_attempt source_tree_true)).
Proof.
 intro Valid; apply Forall_forall with(x:=source_tree_true_recovery)in Valid; [|exact(proj2 source_tree_true_emits_recovery)].
 pose proof(Valid(fun _=>0)explicit_world(caller_cells_model _ _ _))as Bad.
 assert(cevaluates(fun _=>0)explicit_world(CAtom(EValue(Lit 1)))1)as Eval by(repeat constructor).
 assert(1=0)by(eapply cevaluates_deterministic; [exact Eval|exact Bad]); discriminate.
Qed.
