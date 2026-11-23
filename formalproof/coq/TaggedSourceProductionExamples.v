From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions
 ReadSourceAssertions RecursiveReadPredicates ReadPredicateDeclarations ResourceProduction CheckedArgumentExposure
 TaggedSourceProduction SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples RefiningExplicitExamples.
Import ListNotations.
Definition produced_source_conditions :=ReadNL 0[BValue(QFree(Lit 9))]
 (ReadAtom(ReadPure(fun values=>values=[7]))[BValue(QFree(Lit 7))]).
Definition tagged_production_attempt :=produce_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]produced_source_conditions 17 90[]
 (fun next out ll=>(Nat.leb 19 next && Nat.eqb(length(eta(freeze out)))1 && Nat.eqb(length(h(freeze out)))1,ll)).
Definition tagged_production_log :=Eval cbv in snd tagged_production_attempt.
Example tagged_production_runs :tagged_production_attempt=(true,tagged_production_log).
Proof. reflexivity. Qed.
Theorem tagged_production_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl tagged_production_log.
Proof.
 constructor; [intros rho w Model|constructor].
 change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 recursive_source_context[][BValue(QFree(Lit 7));BValue(QFree(Lit 9))]rho w).
 apply storage_arguments_exposure.
 - repeat constructor.
 - repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Definition produced_source_wrong :=ReadNL 0[BValue(QFree(Lit 9))]
 (ReadAtom(ReadPure(fun values=>values=[8]))[BValue(QFree(Lit 7))]).
Definition wrong_production_attempt :=produce_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]produced_source_wrong 17 91[]
 (fun _ out ll=>(Nat.eqb(length(eta(freeze out)))1,ll)).
Example wrong_production_emits_branch :fst wrong_production_attempt=true.
Proof. reflexivity. Qed.
From HybridQCP Require Import CertifiedTaggedSourceExamples.
(* Capture the actual continuation snapshot in an ordinary, trivially valid
   log entry; this does not change the produced state or its assumptions. *)
Definition production_snapshot f := antecedent(hd
 (HVC 92(freeze recursive_source_context)(fun _ _=>True))
 (snd(produce_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]f 17 90[](fun _ out ll=>(true,HVC 92(freeze out)(fun _ _=>True)::ll))))).
Definition production_valuation x :=if Nat.eq_dec x 17 then 7 else 9.
Theorem produced_snapshot_inhabited :snapshot_models
 (recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 production_valuation(production_snapshot produced_source_conditions)explicit_world.
Proof.
 pose proof(original_context_model(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl production_valuation)
 as[Heap[Cache[Env[Path NL]]]].
 split; [exact Heap|]; split; [exact Cache|]; split; [exact Env|]; split.
 - constructor; [constructor|]. constructor; [cbn; repeat split; try constructor; reflexivity|constructor].
 - constructor; [exact I|constructor].
Qed.
Theorem false_production_snapshot_unreachable rho w :~snapshot_models
 (recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho(production_snapshot produced_source_wrong)w.
Proof.
 intros[_[_[_[Path _]]]]. inversion Path as[|P ps First Rest]; subst.
 inversion Rest as[|P2 ps2 Second Tail]; subst. cbn in Second.
 destruct Second as[[Pure Conditions][Equal Tests]].
 change([rho 17]=[8])in Pure; change([7;9]=[rho 17;rho 18])in Equal; congruence.
Qed.
Example produced_nl_is_explicit :eta(production_snapshot produced_source_conditions)=[NLAtom 0[Sym 18]].
Proof. reflexivity. Qed.
Theorem produced_parameter_facts rho w :snapshot_models
 (recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl
 rho(production_snapshot produced_source_conditions)w ->rho 17=7 /\rho 18=9.
Proof.
 intros[_[_[_[Path _]]]]. inversion Path as[|P ps First Rest]; subst.
 inversion Rest as[|P2 ps2 Second Tail]; subst; cbn in Second.
 destruct Second as[Conditions[Equal Tests]].
 change([7;9]=[rho 17;rho 18])in Equal; inversion Equal; auto.
Qed.
From HybridQCP Require Import TaggedSourceConsumeExamples.
Definition tagged_data_production_attempt :=produce_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 recursive_source_context[]source_consume_data 17 93[]
 (fun _ out ll=>(Nat.eqb(length(h(freeze out)))2,ll)).
Definition tagged_data_production_log :=Eval cbv in snd tagged_data_production_attempt.
Example tagged_data_production_runs :tagged_data_production_attempt=(true,tagged_data_production_log).
Proof. reflexivity. Qed.
Theorem tagged_data_production_log_valid :log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl tagged_data_production_log.
Proof.
 constructor; [intros rho w Model|constructor].
 change(argument_exposure_goal(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)
 (add_resources recursive_source_context[Storage(Cell(Sym 17)0(Some(Sym 18)))])[]
 [BValue(QFree(Lit 1));BValue(QFree(Lit 7))]rho w).
 apply storage_arguments_exposure.
 - repeat constructor.
 - repeat constructor; intros resolved E; inversion E; cbn; exact I.
Qed.
Example produced_heap_contains_return_and_private :
 In(Storage(Cell(Sym 17)0(Some(Sym 18))))(h(production_snapshot source_consume_data)) /\
 In(Storage(Cell(Lit 2)1(Some(Lit 9))))(h(production_snapshot source_consume_data)).
Proof. split; cbn; auto. Qed.
