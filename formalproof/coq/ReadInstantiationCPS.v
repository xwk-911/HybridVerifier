From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume ResourceProduction
 QuantifiedAssertions MixedAssertions RefiningLoad ReadSourceAssertions ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation
 AutomaticReadSourceCases AutomaticSeededSource AutomaticSeededProduction AutomaticSeededConsume SourceAssertionWellFormed InstantiatedSourceConsume.
Import ListNotations.
Set Implicit Arguments.
Theorem instantiated_compilation_model check context args f out start pred nl rho w p :
 instantiate_read_source args f=Some out ->
 (mixed_meaning pred nl rho[]w(compile_seeded_source check context[]out start)p <->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context args f start)p).
Proof. intro I; rewrite(@compile_instantiated_source check context args f out start I); reflexivity. Qed.
Theorem produce_seeded_instantiation check context args f out start log Q :instantiate_read_source args f=Some out ->
 produce_seeded_source check context[]out start log Q=produce_seeded_source check context args f start log Q.
Proof. intro I; unfold produce_seeded_source; rewrite(@compile_instantiated_source check context args f out start I); reflexivity. Qed.
Theorem well_formed_seeded_instantiation check context args f out start log Q :instantiate_read_source args f=Some out ->
 well_formed_seeded_source check context[]out start log Q=well_formed_seeded_source check context args f start log Q.
Proof. intro I; unfold well_formed_seeded_source; rewrite(@compile_instantiated_source check context args f out start I); reflexivity. Qed.
Theorem consume_seeded_instantiation pred nl cert check loc context args f out origin case_choice path_choice witnesses s plan log Q :
 instantiate_read_source args f=Some out ->
 consume_seeded_source pred nl cert check loc context[]out origin case_choice path_choice witnesses s plan log Q=
 consume_seeded_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q.
Proof. intro I; unfold consume_seeded_source; rewrite(@automatic_instantiated_cases args f out origin I); reflexivity. Qed.
Definition produce_instantiated_source check context args f start log Q :=match instantiate_read_source args f with
 |Some out=>produce_seeded_source check context[]out start log Q|None=>(false,log)end.
Definition well_formed_instantiated_source check context args f start log Q :=match instantiate_read_source args f with
 |Some out=>well_formed_seeded_source check context[]out start log Q|None=>(false,log)end.
Theorem produce_instantiated_total check context args f start log Q :read_formula_scoped(length args)f ->
 produce_instantiated_source check context args f start log Q=produce_seeded_source check context args f start log Q.
Proof.
 intro Scope; destruct(@scoped_read_formula_instantiates f 0 args Scope)as[out I].
 unfold produce_instantiated_source,instantiate_read_source; rewrite I; apply produce_seeded_instantiation,I.
Qed.
Theorem well_formed_instantiated_total check context args f start log Q :read_formula_scoped(length args)f ->
 well_formed_instantiated_source check context args f start log Q=well_formed_seeded_source check context args f start log Q.
Proof.
 intro Scope; destruct(@scoped_read_formula_instantiates f 0 args Scope)as[out I].
 unfold well_formed_instantiated_source,instantiate_read_source; rewrite I; apply well_formed_seeded_instantiation,I.
Qed.
Theorem consume_instantiated_total pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q :
 read_formula_scoped(length args)f ->
 consume_instantiated_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q=
 consume_seeded_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q.
Proof.
 intro Scope; destruct(@scoped_read_formula_instantiates f 0 args Scope)as[out I].
 unfold consume_instantiated_source,instantiate_read_source; rewrite I; apply consume_seeded_instantiation,I.
Qed.
Theorem produce_instantiated_source_sound pred nl rho check context w args f start logical_owned private_owned log Q final :
 symcheck_sound check ->models pred nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars args) ->below start(read_formula_vars f) ->read_formula_scoped(length args)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context args f start ->
 read_source_meaning pred nl rho(terms_denote rho args)w f logical_owned ->
 heap_meaning pred rho(h(freeze context))(wmem w)private_owned ->subperm private_owned(wperm w) ->
 subperm logical_owned(wperm w) ->disjoint logical_owned private_owned ->
 (forall next,preserves_log(Q next)) ->produce_instantiated_source check context args f start log Q=(true,final) ->log_valid pred nl final ->
 exists rho' next out pout owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models pred nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning pred rho'(h(freeze out))(wmem w)pout /\joins(fun _=>False)owned pout /\
 Q next out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Model Wf Bound Args Vars Scope Shape Coverage Source Heap SubPrivate SubSource Apart Keep Run Valid.
 rewrite(produce_instantiated_total check context args f start log Q Scope)in Run.
 eapply produce_seeded_source_sound; eassumption.
Qed.
