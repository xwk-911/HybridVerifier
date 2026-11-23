From Coq Require Import List Bool Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions BoundReadExpressions ReadSourceAssertions
 ReadSourceInstantiation TaggedSourceInstantiation CertifiedTaggedSourceConsume CertifiedTaggedSourceExamples TaggedSourceConsumeExamples
 TaggedSourceConsume RecursiveReadPredicates ReadPredicateDeclarations SourceExamples AutomaticPredicateExposureExamples RecursiveSourcePreparationExamples.
Import ListNotations.
Definition parameter_data :=ReadAtom(ReadData 0)[BValue(QBound 0);BValue(QFree(Lit 7))].
Example parameter_data_instance :instantiate_read_source[Lit 1]parameter_data=Some source_consume_data.
Proof. reflexivity. Qed.
Definition instantiated_data_attempt :=consume_instantiated_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[Lit 1]parameter_data 17 82[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example instantiated_data_exact_run :instantiated_data_attempt=certified_data_attempt.
Proof. reflexivity. Qed.
Theorem instantiated_data_valid :fst instantiated_data_attempt=true /\
 log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd instantiated_data_attempt).
Proof. rewrite instantiated_data_exact_run; split; [exact certified_data_runs|exact certified_data_log_valid]. Qed.
(* The outer argument becomes a free term; the existential variable stays
   bound. A substitution that replaces both indices fails this equality. *)
Definition nested_parameter_instance :=ReadExists(ReadOr
 (ReadNL 0[BRead(BValue(QFree(Sym 0)))0](ReadAtom(ReadPredicate 0)[BValue(QFree(Sym 0))]))
 (ReadAtom(ReadData 0)[BValue(QFree(Sym 0));BValue(QBound 0)])).
Example nested_parameter_capture_avoiding :instantiate_read_source[Sym 0]recursive_source_formula=Some nested_parameter_instance.
Proof. reflexivity. Qed.
Example nested_parameter_entire_log :
 consume_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]nested_parameter_instance 17 83[]
 (fun out ll=>(Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll))=source_consume_nested_attempt.
Proof. apply consume_tagged_source_instantiation,nested_parameter_capture_avoiding. Qed.
Example missing_argument_preserves_log (log:list hybrid_vc) :
 consume_instantiated_tagged_source 2 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[]parameter_data 17 87 log(fun _ ll=>(true,ll))=(false,log).
Proof. reflexivity. Qed.
From HybridQCP Require Import ProductionBounds TaggedSourceContinuation.
Definition resuming_data_attempt :=consume_resuming_tagged_source 0 no_solver no_solver nested_exposure_table recursive_source_nl
 (fun _ _=>false)(fun _=>true)recursive_source_context[Lit 1]parameter_data 17 82[]
 (fun next out ll=>(state_boundb next out && Nat.leb 17 next && Nat.ltb 17 next &&
 Nat.eqb(length(h(freeze out)))1 && Nat.eqb(length(hopt(freeze out)))0,ll)).
Example resuming_data_keeps_valid_log :resuming_data_attempt=certified_data_attempt.
Proof. reflexivity. Qed.
Theorem resuming_data_valid :fst resuming_data_attempt=true /\
 log_valid(recursive_read_predicates no_solver nested_exposure_table recursive_source_nl)recursive_source_nl(snd resuming_data_attempt).
Proof. rewrite resuming_data_keeps_valid_log; split; [exact certified_data_runs|exact certified_data_log_valid]. Qed.
