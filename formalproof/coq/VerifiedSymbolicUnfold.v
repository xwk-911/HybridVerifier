From Coq Require Import List.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage SymbolicRecursiveBodies IndexedSymbolicUnfold.
Import ListNotations.
Set Implicit Arguments.
Theorem verified_symbolic_recursive_body_exact check actual_check table nl demand id args start rho w p checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 symcheck_sound check ->symcheck_sound actual_check ->below start(terms_vars args) ->
  nl_footprint_local nl ->nl_demand_sound nl demand ->verify_scoped_declaration check table nl demand id checker=true ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 subperm p(wperm w) ->
 (recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)p <->
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(symbolic_recursive_body actual_check table id args start)p).
Proof.
 intros Checker Sound ActualSound Args Local Demand Accepted CanonicalCoverage ActualCoverage Sub.
 destruct(@verify_scoped_declaration_sound check table nl demand id checker Checker Accepted)as[Scope[Vars[Id Certified]]].
 eapply certified_symbolic_recursive_body_exact; eassumption.
Qed.
Theorem verified_unfold_symbolic_predicate_at_sound check actual_check table nl demand rho s w index id args start owned log Q final checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->
 symcheck_sound check ->symcheck_sound actual_check ->nl_footprint_local nl ->nl_demand_sound nl demand ->
 verify_scoped_declaration check table nl demand id checker=true ->
 below start(terms_vars args) ->nth_error(h(freeze s))index=Some(Predicate id args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze s))(wmem w)owned ->subperm owned(wperm w) ->
 (forall next,preserves_log(Q next)) ->unfold_symbolic_predicate_at actual_check table s index start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out w /\heap_wf(freeze out) /\
 heap_meaning(recursive_read_predicates check table nl)rho'(h(freeze out))(wmem w)owned /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Args Selected CanonicalCoverage ActualCoverage Model InputWf Bound Heap Sub Keep Run Valid.
 destruct(@verify_scoped_declaration_sound check table nl demand id checker Checker Accepted)as[Scope[Vars[Id Certified]]].
 eapply unfold_symbolic_predicate_at_sound; eassumption.
Qed.
