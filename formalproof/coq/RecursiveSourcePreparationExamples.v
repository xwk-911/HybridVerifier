From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions BoundReadExpressions ReadArguments ArgumentCoverage ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadPredicateDeclarations RecursiveReadPredicates ReadCaseArguments ReadSeedParameters RefiningLoad RefiningArguments
 CheckedArgumentExposure RecursiveSeededPreparation RecursiveSourcePreparation SourceExamples
 SupportedDeclarationExamples AutomaticPredicateExposureExamples RefiningExplicitExamples.
Import ListNotations.
Definition recursive_source_context :=State(Snapshot true[][Storage(Cell(Lit 2)1(Some(Lit 9)))]
 [Storage(Cell(Lit 1)0(Some(Lit 7)))][][])[] .
Definition recursive_source_formula :=ReadExists(ReadOr
 (ReadNL 0[BRead(BValue(QBound 1))0](ReadAtom(ReadPredicate 0)[BValue(QBound 1)]))
 (ReadAtom(ReadData 0)[BValue(QBound 1);BValue(QBound 0)])).
Definition recursive_source_nl :nl_interpretation :=fun _ _ _=>True.
Definition recursive_source_attempt :=prepare_recursive_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[Sym 0]recursive_source_formula 17 79[]
 (fun _ _ _ checked paths ll=>(Nat.eqb(length(hopt(freeze checked)))1,ll)).
Example recursive_source_attempt_runs :fst recursive_source_attempt=true.
Proof. reflexivity. Qed.
Example recursive_source_has_two_cases :match automatic_read_source_cases[Sym 0]recursive_source_formula 17 with
 |Some(cases,next)=>length cases=2 /\next=18|None=>False end.
Proof. split; reflexivity. Qed.
Theorem recursive_source_attempt_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 recursive_source_nl(snd recursive_source_attempt).
Proof.
 unfold log_valid,recursive_source_attempt.
 cbv -[vc_valid argument_exposure_goal recursive_read_predicates].
 repeat apply Forall_cons; try apply Forall_nil.
 all: intros rho w Model; apply storage_arguments_exposure.
 all: try solve[repeat constructor].
 all: repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Example recursive_source_missing_bound_rejected :prepare_recursive_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[](ReadAtom(ReadPredicate 0)[BValue(QBound 0)])17 79[](fun _ _ _ _ _ ll=>(true,ll))=(false,[]).
Proof. reflexivity. Qed.
Lemma recursive_source_has_input_model pred rho :read_source_meaning pred recursive_source_nl rho[1]explicit_world recursive_source_formula(fun a=>a=1).
Proof.
 exists 7; right; exists[1;7]; split; [repeat constructor|].
 split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
