From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes PredicateConsume ResourceProduction
 QuantifiedAssertions BoundReadExpressions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 CheckedArgumentExposure TaggedSourceConsume SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
Definition source_consume_data :=ReadAtom(ReadData 0)[BValue(QFree(Lit 1));BValue(QFree(Lit 7))].
Definition source_consume_data_attempt :=consume_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]source_consume_data 17 82[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Definition source_consume_data_log :=Eval cbv in snd source_consume_data_attempt.
Example source_consume_data_runs :source_consume_data_attempt=(true,source_consume_data_log).
Proof. reflexivity. Qed.
Theorem source_consume_data_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 recursive_source_nl source_consume_data_log.
Proof.
 constructor; [intros rho w Model; constructor|].
 constructor; [intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other]; exists pc; split; [intros x Own; apply Sub,J; left; exact Own|exact Cell]|].
 constructor.
 - intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
   exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
   exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
   split; [exact Cell|]; split; [constructor|intros x F; contradiction].
 - constructor.
   + intros rho w[[owned[Sub[pc[pr[D[J[Cell Rest]]]]]]]Other].
     exists pc; split; [intros x Own; apply Sub,J; left; exact Own|].
     exists pc,(fun _=>False); split; [intros x H F; contradiction|]; split; [intro x; tauto|].
     split; [exact Cell|]; split; [constructor|intros x F; contradiction].
   + constructor; [intros rho w Model|constructor].
     change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
       (add_resources recursive_source_context[Storage(Cell(Sym 17)0(Some(Sym 18)))])[]
       [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
     apply storage_arguments_exposure.
     * repeat constructor.
     * repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Definition source_consume_nested_attempt :=consume_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[Sym 0]recursive_source_formula 17 83[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example source_consume_nested_runs :fst source_consume_nested_attempt=true.
Proof. reflexivity. Qed.
Example source_consume_missing_bound_rejected :consume_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[](ReadAtom(ReadPredicate 0)[BValue(QBound 0)])17 83[]
 (fun _ ll=>(true,ll))=(false,[]).
Proof. reflexivity. Qed.
