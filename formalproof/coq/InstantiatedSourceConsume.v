From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions MixedAssertions MixedMatching ReadSourceAssertions ReadSourceInstantiation ReadInstantiationProperties
 AutomaticSeededSource AutomaticSeededConsume AutomaticSeededEvidence ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations CertifiedPredicateEnvironment.
Import ListNotations.
Set Implicit Arguments.
Definition consume_instantiated_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q :=
 match instantiate_read_source args f with
 |Some body=>consume_seeded_source pred nl cert check loc context[]body origin case_choice path_choice witnesses s plan log Q
 |None=>(false,log)end.
Lemma consume_instantiated_source_keeps pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q :
 preserves_log Q ->forall vc,In vc log ->In vc(snd(consume_instantiated_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q)).
Proof.
 intros Keep vc Member; unfold consume_instantiated_source; destruct(instantiate_read_source args f); [apply consume_seeded_source_keeps; assumption|exact Member].
Qed.
Theorem consume_instantiated_source_reflects pred nl rho cert check loc context args f origin case_choice path_choice witnesses s w plan log Q final :
 symcheck_sound check ->policy_sound pred cert ->models pred nl rho s w ->heap_wf(freeze s) ->
 models pred nl rho context w ->bounded_state origin context ->below origin(terms_vars args) ->below origin(read_formula_vars f) ->
 preserves_log Q ->consume_instantiated_source pred nl cert check loc context args f origin case_choice path_choice witnesses s plan log Q=(true,final) ->
 log_valid pred nl final ->exists logical_owned pc out ll lf,
 read_source_meaning pred nl rho(terms_denote rho args)w f logical_owned /\subperm logical_owned(wperm w) /\subperm pc(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf.
Proof.
 intros Sound Policy Model Wf Context Bound Args Vars Keep Run Valid; unfold consume_instantiated_source in Run.
 destruct(instantiate_read_source args f)as[body|]eqn:I; [|discriminate].
 assert(below origin(read_formula_vars body))as BodyVars by(eapply instantiate_read_formula_bounded; eassumption).
 destruct(@consume_seeded_source_reflects pred nl rho cert check loc context[]body origin case_choice path_choice witnesses s w plan log Q final
 Sound Policy Model Wf Context Bound ltac:(intros x F; contradiction)BodyVars Keep Run Valid)
 as(owned & logical_owned & pc & out & ll & lf & Compiled & SubFull & Source & SubLogical & Sub & Rest).
 exists logical_owned,pc,out,ll,lf; split; [|split; [exact SubLogical|split; [exact Sub|exact Rest]]].
 apply(@instantiate_read_formula_meaning f 0 args body pred nl rho[]w logical_owned eq_refl I); exact Source.
Qed.
Theorem certified_symbolic_source_instance check table nl demand id args body rho w p :
 symcheck_sound check ->below 0(read_formula_vars(read_predicate_body(table id))) ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 instantiate_read_source args(read_predicate_body(table id))=Some body ->subperm p(wperm w) ->
 recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)p ->
 exists logical_owned,subperm logical_owned p /\read_source_meaning(recursive_read_predicates check table nl)nl rho[]w body logical_owned.
Proof.
 intros Sound Vars Local Demand Certified I Sub Block.
 destruct(@certified_recursive_source check table nl demand id(terms_denote rho args)rho w p Sound Vars Local Demand Certified Sub Block)
 as[Arity[q[Included Source]]].
 exists q; split; [exact Included|].
 apply(@instantiate_read_formula_meaning(read_predicate_body(table id))0 args body _ nl rho[]w q eq_refl I); exact Source.
Qed.
Theorem scoped_symbolic_source_instance check table nl demand id args rho w p :
 read_predicate_scoped(table id) ->length args=read_predicate_arity(table id) ->
 symcheck_sound check ->below 0(read_formula_vars(read_predicate_body(table id))) ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 subperm p(wperm w) ->recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)p ->
 exists body logical_owned,instantiate_read_source args(read_predicate_body(table id))=Some body /\
 subperm logical_owned p /\read_source_meaning(recursive_read_predicates check table nl)nl rho[]w body logical_owned.
Proof.
 intros Scope Arity Sound Vars Local Demand Certified Sub Block.
 destruct(@scoped_read_formula_instantiates(read_predicate_body(table id))0 args ltac:(cbn; rewrite Arity; exact Scope))as[body I].
 destruct(@certified_symbolic_source_instance check table nl demand id args body rho w p Sound Vars Local Demand Certified I Sub Block)as[q[Included Source]].
 exists body,q; auto.
Qed.
