From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume PredicatePrecision
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions MixedProduction MixedMatching MixedConsumeCPS
 ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport
 SupportedPredicateDeclarations SourceExposureCoverage SymbolicRecursiveBodies.
Import ListNotations.
Set Implicit Arguments.
Definition produce_symbolic_recursive_body check table s id args start log Q :=
 produce_mixed check s(symbolic_recursive_body check table id args start)start log Q.
Definition consume_symbolic_recursive_body check actual_check table nl cert keep loc s id args start plan log Q :=
 consume_mixed(recursive_read_predicates check table nl)nl cert actual_check keep loc s
 (symbolic_recursive_body actual_check table id args start)plan log Q.
Theorem produce_symbolic_recursive_body_sound check actual_check table nl demand rho s w id args start po pc log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)po ->subperm po(wperm w) ->
 recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)pc ->subperm pc(wperm w) ->disjoint pc po ->
 (forall next,preserves_log(Q next)) ->produce_symbolic_recursive_body actual_check table s id args start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out pout ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)pout /\joins po pc pout /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Model Wf Bound Heap Subo Block Subc Apart Keep Run Valid.
 assert(mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(symbolic_recursive_body actual_check table id args start)pc)as Body.
 { apply(@certified_symbolic_recursive_body_exact check actual_check table nl demand id args start rho w pc
     Sound ActualSound Args Closed Scope Local Demand Certified CanonicalCoverage ActualCoverage Subc),Block. }
 eapply produce_mixed_sound; try eassumption.
 apply symbolic_recursive_body_bounded.
Qed.
Theorem consume_symbolic_recursive_body_sound check actual_check table nl demand rho cert keep loc s w id args start plan log Q final :
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 declaration_supported check table nl demand id ->below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 policy_sound(recursive_read_predicates check table nl)cert ->models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->preserves_log Q ->
 consume_symbolic_recursive_body check actual_check table nl cert keep loc s id args start plan log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists pc out ll lf,subperm pc(wperm w) /\recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)pc /\
 symbolic_models(recursive_read_predicates check table nl)rho(freeze out)(transfer w pc) /\heap_wf(freeze out) /\
 Q out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Sound ActualSound Local Demand Certified Closed Scope Args CanonicalCoverage ActualCoverage Policy Model Wf Keep Run Valid.
 destruct(@consume_mixed_sound(recursive_read_predicates check table nl)nl rho cert actual_check keep loc s w
 (symbolic_recursive_body actual_check table id args start)plan log Q final ActualSound Policy Model Wf Keep Run Valid)
 as[pc[out[ll[lf[Sub[Body Rest]]]]]].
 exists pc,out,ll,lf; split; [exact Sub|]. split; [|exact Rest].
 apply(@certified_symbolic_recursive_body_exact check actual_check table nl demand id args start rho w pc
     Sound ActualSound Args Closed Scope Local Demand Certified CanonicalCoverage ActualCoverage Sub),Body.
Qed.
