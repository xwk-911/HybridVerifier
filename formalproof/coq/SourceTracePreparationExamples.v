From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState EvalModes QuantifiedAssertions
 BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation ReadInstantiationExamples ReadCompilationExchangeExamples
 BoundValueReadTrace ArgumentReadFootprint PreparedReadTrace SourceValueReadTrace PreparedSourceReadTrace
 SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition source_trace_valuation :valuation :=fun x=>if Nat.eqb x 0 then 1 else 7.
Definition source_parameter_trace_args :=[BRead(BValue(QBound 0))0].
Theorem symbolic_literal_parameter_traces rho canonical w values reads :
 argument_reads rho [Sym 0] w source_parameter_trace_args values reads <->
 argument_reads canonical [Lit(rho 0)] w source_parameter_trace_args values reads.
Proof.
 apply(@closed_argument_trace_literalization source_parameter_trace_args rho canonical [Sym 0] w values reads).
 - repeat constructor; cbn; lia.
 - intros x Member; cbn in Member; contradiction.
Qed.
Lemma prepared_binder_exact_trace :source_value_trace no_pred read_nl source_trace_valuation []
 initialized_unknown_world prepared_binder_instance(fun x=>x=1)[1].
Proof.
 change(exists pa pb ra rb,disjoint pa pb /\joins pa pb(fun x=>x=1) /\
 source_value_trace no_pred read_nl source_trace_valuation [] initialized_unknown_world
   (ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QFree(Sym 1))])pa ra /\
 source_value_trace no_pred read_nl source_trace_valuation [] initialized_unknown_world
   (ReadNL 0[BValue(QFree(Sym 0))](ReadAtom(ReadData 0)[BValue(QFree(Sym 0));BRead(BValue(QFree(Sym 0)))0]))pb rb /\[1]=ra++rb).
 exists(fun _=>False),(fun x=>x=1),[],[1]; split; [intros x F H; contradiction|].
 split; [intro x; tauto|]. split.
 - exists[7]; split.
   + change(argument_value_reads source_trace_valuation [] initialized_unknown_world [BValue(QFree(Sym 1))][7]([]++[])).
     constructor; [constructor; reflexivity|constructor].
   + split; [reflexivity|intros x F; contradiction].
 - split; [|reflexivity]. exists[1],[],[1]; split.
   + change(argument_value_reads source_trace_valuation [] initialized_unknown_world [BValue(QFree(Sym 0))][1]([]++[])).
     constructor; [constructor; reflexivity|constructor].
   + split; [split; [reflexivity|split; [discriminate|exists 7; reflexivity]]|]. split; [|reflexivity].
     exists[1;7]; split.
     * change(argument_value_reads source_trace_valuation [] initialized_unknown_world
       [BValue(QFree(Sym 0));BRead(BValue(QFree(Sym 0)))0][1;7]([]++([1]++[]))).
       constructor; [constructor; reflexivity|]. constructor; [|constructor].
       change(bound_value_reads source_trace_valuation [] initialized_unknown_world(BRead(BValue(QFree(Sym 0)))0)7([]++[1])).
       eapply BVR_read; [constructor; reflexivity|reflexivity|discriminate|reflexivity].
     * split; [discriminate|]. split; [reflexivity|intro x; reflexivity].
Qed.
Theorem original_binder_exact_trace :source_value_trace no_pred read_nl source_trace_valuation [1]
 initialized_unknown_world binder_read_template(fun x=>x=1)[1].
Proof.
 exact(@prepared_source_value_trace_reflect binder_read_template no_pred read_nl source_trace_valuation [Sym 0]
 1 prepared_binder_instance 2 initialized_unknown_world(fun x=>x=1)[1]eq_refl prepared_binder_exact_trace).
Qed.
Theorem original_binder_trace_erases :read_source_meaning no_pred read_nl source_trace_valuation [1]
 initialized_unknown_world binder_read_template(fun x=>x=1).
Proof. eapply source_value_trace_erases; exact original_binder_exact_trace. Qed.
Example source_trace_keeps_existential_witness :exists v,
 source_value_trace no_pred read_nl source_trace_valuation [v;1] initialized_unknown_world
 (ReadSep(ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QBound 0)])
 (ReadNL 0[BValue(QBound 1)](ReadAtom(ReadData 0)[BValue(QBound 1);BRead(BValue(QBound 1))0])))
 (fun x=>x=1)[1].
Proof. exact original_binder_exact_trace. Qed.
