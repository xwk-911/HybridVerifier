From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions BoundReadExpressions ReadArguments ReadSourceAssertions ReadSourcePreparation ReadSourceInstantiation
 ReadInstantiationProperties ReadInstantiationCompilation ReadInstantiationCPS ReadInstantiationExamples
 MixedAssertions GroundChecker AutomaticSeededSource AutomaticSeededProduction AutomaticSeededConsume SourceAssertionWellFormed
 InstantiatedSourceConsume RecursiveReadPredicates SourceExamples RefiningLoadExamples.
Import ListNotations.
Definition prepared_binder_instance :=ReadSep
 (ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QFree(Sym 1))])
 (ReadNL 0[BValue(QFree(Sym 0))](ReadAtom(ReadData 0)[BValue(QFree(Sym 0));BRead(BValue(QFree(Sym 0)))0])).
Example binder_preparation_preserves_argument :
 prepare_read_source[Sym 0]binder_read_template 1=Some(prepared_binder_instance,2) /\
 prepare_read_source[]binder_read_instance 1=Some(prepared_binder_instance,2).
Proof. split; reflexivity. Qed.
Theorem binder_compilation_identical check context start :
 compile_seeded_source check context[]binder_read_instance start=
 compile_seeded_source check context[Sym 0]binder_read_template start.
Proof. apply compile_instantiated_source,symbolic_argument_not_captured. Qed.
Theorem binder_compiled_footprint_identical check context start pred nl rho w p :
 mixed_meaning pred nl rho[]w(compile_seeded_source check context[]binder_read_instance start)p <->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context[Sym 0]binder_read_template start)p.
Proof. rewrite binder_compilation_identical; reflexivity. Qed.
Example direct_parameter_consumption_same_log :
 consume_seeded_source no_pred read_nl conservative_policy ground_checker 0 owned_predicate_context[Sym 0]parameter_cell_template
 1 0 0[Sym 0;Lit 7]parameter_cell_input parameter_cell_plan[](fun _ log=>(true,log))=(true,parameter_cell_log).
Proof.
 rewrite <-(@consume_instantiated_total no_pred read_nl conservative_policy ground_checker 0 owned_predicate_context[Sym 0]parameter_cell_template
 1 0 0[Sym 0;Lit 7]parameter_cell_input parameter_cell_plan[](fun _ log=>(true,log))ltac:(repeat constructor)).
 exact parameter_cell_run.
Qed.
Lemma binder_template_scoped :read_formula_scoped 1 binder_read_template.
Proof. repeat constructor; lia. Qed.
Definition binder_production :=produce_instantiated_source ground_checker owned_predicate_context[Sym 0]binder_read_template 1[](fun _ _ log=>(true,log)).
Example binder_production_success :binder_production=(true,[]).
Proof. reflexivity. Qed.
Example binder_wellformed_paths_identical :
 well_formed_instantiated_source ground_checker owned_predicate_context[Sym 0]binder_read_template 1[](fun _ _ log=>(true,log))=
 well_formed_seeded_source ground_checker owned_predicate_context[Sym 0]binder_read_template 1[](fun _ _ log=>(true,log)).
Proof. apply well_formed_instantiated_total,binder_template_scoped. Qed.
Local Opaque produce_instantiated_source.
Theorem binder_production_actual_model :exists rho' next out,
 agrees_below 1 parameter_cell_valuation rho' /\bounded_state next out /\models no_pred read_nl rho' out initialized_unknown_world.
Proof.
 destruct(@produce_instantiated_source_sound no_pred read_nl parameter_cell_valuation ground_checker owned_predicate_context initialized_unknown_world
 [Sym 0]binder_read_template 1(fun a=>a=1)(fun _=>False)[](fun _ _ log=>(true,log))[]
 ground_checker_sound(owned_predicate_context_model _ _ _ _)ltac:(split; [constructor|reflexivity])
 ltac:(intros x F; contradiction)ltac:(intros x[<-|F]; [lia|contradiction])ltac:(intros x F; cbn in F; contradiction)
 binder_template_scoped ltac:(constructor)
 ltac:(repeat constructor; intros resolved E; inversion E; repeat constructor)
 binder_read_template_model ltac:(intros a F; contradiction)ltac:(intros a F; contradiction)
 ltac:(intros a H; exact H)ltac:(intros a H F; contradiction)ltac:(intros next s log vc Member; exact Member)
 binder_production_success ltac:(constructor))
 as(rho' & next & out & pout & owned & ll & lf & Agree & Le & Bound & Model & Rest).
 exists rho',next,out; auto.
Qed.
From HybridQCP Require Import ReadSourceEmbedding.
Definition colliding_binder_instance :=ReadSep
 (ReadAtom(ReadPure(fun vs=>vs=[7]))[BValue(QFree(Sym 0))])
 (ReadNL 0[BValue(QFree(Sym 0))](ReadAtom(ReadData 0)[BValue(QFree(Sym 0));BRead(BValue(QFree(Sym 0)))0])).
Example nonfresh_preparation_collides :prepare_read_source[Sym 0]binder_read_template 0=Some(colliding_binder_instance,1).
Proof. reflexivity. Qed.
Theorem nonfresh_preparation_loses_model p :
 ~read_source_meaning no_pred read_nl parameter_cell_valuation[]initialized_unknown_world colliding_binder_instance p.
Proof.
 intros[pa[pb[D[J[Pure Body]]]]].
 apply(@value_atom_meaning no_pred read_nl parameter_cell_valuation[]initialized_unknown_world
 (ReadPure(fun vs=>vs=[7]))[QFree(Sym 0)]pa)in Pure.
 destruct Pure as[Wrong Empty]; discriminate Wrong.
Qed.
Theorem fresh_start_is_necessary :
 read_source_meaning no_pred read_nl parameter_cell_valuation[1]initialized_unknown_world binder_read_template(fun a=>a=1) /\
 ~read_source_meaning no_pred read_nl parameter_cell_valuation[]initialized_unknown_world colliding_binder_instance(fun a=>a=1).
Proof. split; [exact binder_read_template_model|apply nonfresh_preparation_loses_model]. Qed.
