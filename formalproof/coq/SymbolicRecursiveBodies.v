From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 MixedAssertions ReadSourceAssertions AutomaticSeededSource ReadPredicateDeclarations RecursiveReadPredicates RecursiveReadPredicateCPS
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations CertifiedPredicateEnvironment SourceExposureCoverage ExposedSourceExchange.
Import ListNotations.
Set Implicit Arguments.
Definition symbolic_recursive_body check(table:read_predicate_table)id args start :=
 if Nat.eqb(length args)(read_predicate_arity(table id))
 then compile_seeded_source check owned_predicate_context args(read_predicate_body(table id))start
 else HPhi(QAtom(QRelation(fun _=>False)[])).
Lemma symbolic_recursive_body_bounded check table id args start :below start(hformula_vars(symbolic_recursive_body check table id args start)).
Proof. unfold symbolic_recursive_body; destruct(Nat.eqb _ _); [apply compile_seeded_source_bounded|intros x F; contradiction]. Qed.
Lemma symbolic_recursive_body_arity pred nl rho w check table id args start p :
 mixed_meaning pred nl rho[]w(symbolic_recursive_body check table id args start)p ->length args=read_predicate_arity(table id).
Proof.
 unfold symbolic_recursive_body; destruct(Nat.eqb _ _)eqn:E; [intros _; apply Nat.eqb_eq,E|intros[F Empty]; contradiction].
Qed.
Theorem symbolic_body_canonical_exchange pred nl rho canonical check actual_check table id args start w p :
 symcheck_sound check ->symcheck_sound actual_check ->below start(terms_vars args) ->
 below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 source_exposure_coverage pred nl owned_predicate_context(map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage pred nl owned_predicate_context args(read_predicate_body(table id))start ->
 ((mixed_meaning pred nl canonical[]w(recursive_body_formula check table id(terms_denote rho args))p /\subperm p(wperm w)) <->
 (mixed_meaning pred nl rho[]w(symbolic_recursive_body actual_check table id args start)p /\subperm p(wperm w))).
Proof.
 intros Sound ActualSound Args Closed Scope CanonicalCoverage ActualCoverage.
 unfold recursive_body_formula,symbolic_recursive_body; unfold terms_denote at 1; rewrite length_map.
 destruct(Nat.eqb(length args)(read_predicate_arity(table id)))eqn:Arity; [|reflexivity].
 apply Nat.eqb_eq in Arity; apply exposed_closed_source_canonical_compilation; try assumption.
 rewrite Arity; exact Scope.
Qed.
Theorem certified_symbolic_recursive_body_exact check actual_check table nl demand id args start rho w p :
 symcheck_sound check ->symcheck_sound actual_check ->below start(terms_vars args) ->
 below 0(read_formula_vars(read_predicate_body(table id))) ->read_predicate_scoped(table id) ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->declaration_supported check table nl demand id ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context
   (map Lit(terms_denote rho args))(read_predicate_body(table id))0 ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))start ->
 subperm p(wperm w) ->
 (recursive_read_predicates check table nl id(terms_denote rho args)(wmem w)p <->
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(symbolic_recursive_body actual_check table id args start)p).
Proof.
 intros Sound ActualSound Args Closed Scope Local Demand Certified CanonicalCoverage ActualCoverage Sub; split.
 - intro Block.
   destruct(@certified_recursive_body_ambient check table nl demand id(terms_denote rho args)predicate_zero_valuation w p
     Local Demand Certified Sub Block)as[Arity Body].
   apply(proj1(@symbolic_body_canonical_exchange(recursive_read_predicates check table nl)nl rho predicate_zero_valuation
     check actual_check table id args start w p Sound ActualSound Args Closed Scope CanonicalCoverage ActualCoverage)); auto.
 - intro Body.
   pose proof(@symbolic_recursive_body_arity(recursive_read_predicates check table nl)nl rho w actual_check table id args start p Body)as Arity.
   assert(mixed_meaning(recursive_read_predicates check table nl)nl predicate_zero_valuation[]w
     (recursive_body_formula check table id(terms_denote rho args))p)as Canonical.
   { apply(proj2(@symbolic_body_canonical_exchange(recursive_read_predicates check table nl)nl rho predicate_zero_valuation
     check actual_check table id args start w p Sound ActualSound Args Closed Scope CanonicalCoverage ActualCoverage)); auto. }
   eapply certified_recursive_body_folds; [exact Local|exact Demand|exact Certified| |exact Sub|exact Canonical].
   unfold terms_denote; rewrite length_map; exact Arity.
Qed.
