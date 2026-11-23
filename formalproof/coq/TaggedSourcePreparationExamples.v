From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 RefiningArguments TaggedHeapPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation
 SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples TaggedPartitionExamples.
Import ListNotations.
Definition tagged_source_attempt :=prepare_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[Sym 0]recursive_source_formula 17 79[]
 (fun _ _ _ checked paths ll=>(Nat.eqb(length(hopt(freeze checked)))1 &&
 forallb(fun pair=>Nat.eqb(length(snd pair))(length(h(freeze(refined_context(fst pair))))) &&
 Nat.eqb(length(partition_side false(snd pair)))1 &&
 forallb is_private_marker(partition_side false(snd pair)))paths,ll)).
Example tagged_source_attempt_runs :fst tagged_source_attempt=true.
Proof. reflexivity. Qed.
Example tagged_source_same_log :snd tagged_source_attempt=snd recursive_source_attempt.
Proof. reflexivity. Qed.
Theorem tagged_source_attempt_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 recursive_source_nl(snd tagged_source_attempt).
Proof. rewrite tagged_source_same_log; exact recursive_source_attempt_log_valid. Qed.
Example tagged_source_missing_bound_rejected :prepare_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[](ReadAtom(ReadPredicate 0)[BValue(QBound 0)])17 79[](fun _ _ _ _ _ ll=>(true,ll))=(false,[]).
Proof. reflexivity. Qed.
