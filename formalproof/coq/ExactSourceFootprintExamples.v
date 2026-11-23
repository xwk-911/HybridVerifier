From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes GroundChecker QuantifiedAssertions QuantifiedSupport
 BoundReadExpressions ReadArguments ArgumentCoverage ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments
 AutomaticSeededSource MixedAssertions ExpressionReadFootprint ExactSourceFootprint SourceCompilationExchange
 RecursiveReadPredicates SourceExamples RefiningLoadExamples ReadInstantiationExamples SourceTracePreparationExamples.
Import ListNotations.
Lemma binder_source_scoped :read_formula_scoped 1 binder_read_template.
Proof. repeat constructor; cbn; lia. Qed.
Lemma binder_source_closed :below 0(read_formula_vars binder_read_template).
Proof. intros x F; contradiction. Qed.
Lemma binder_source_coverage arg start :seeded_source_coverage owned_predicate_context[arg]binder_read_template start.
Proof. cbn; repeat constructor; intros resolved Run; inversion Run; cbn; exact I. Qed.
Theorem binder_full_canonical_exchange pred nl rho canonical check actual_check w owned :
 symcheck_sound check ->symcheck_sound actual_check ->
 ((mixed_meaning pred nl canonical[]w(compile_seeded_source check owned_predicate_context[Lit(rho 0)]binder_read_template 0)owned /\subperm owned(wperm w)) <->
 (mixed_meaning pred nl rho[]w(compile_seeded_source actual_check owned_predicate_context[Sym 0]binder_read_template 17)owned /\subperm owned(wperm w))).
Proof.
 intros Sound ActualSound.
 apply(@closed_source_canonical_compilation pred nl rho canonical check actual_check w[Sym 0]binder_read_template 17 owned).
 - exact Sound.
 - exact ActualSound.
 - intros x[<-|[]]; lia.
 - exact binder_source_closed.
 - exact binder_source_scoped.
 - apply binder_source_coverage.
 - apply binder_source_coverage.
Qed.
Theorem binder_symbolic_compiles_exactly check :symcheck_sound check ->
 mixed_meaning no_pred read_nl source_trace_valuation[]initialized_unknown_world
 (compile_seeded_source check owned_predicate_context[Sym 0]binder_read_template 17)(fun x=>x=1).
Proof.
 intro Sound.
 destruct(@source_seeded_exact_footprint no_pred read_nl source_trace_valuation check owned_predicate_context initialized_unknown_world
 [Sym 0]binder_read_template 17(fun x=>x=1)(fun _=>False)[1]Sound(owned_predicate_context_model _ _ _ _)
 ltac:(intros x F; contradiction)ltac:(intros x[<-|[]]; lia)ltac:(intros x F; contradiction)
 binder_source_scoped ltac:(constructor)(binder_source_coverage (Sym 0)17)original_binder_exact_trace
 ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)ltac:(intros x H; exact H)
 ltac:(intros x H F; contradiction))as[Formula Sub].
 eapply compiled_seeded_source_permission_equivalent; [intros x F; contradiction|intros x[<-|[]]; lia|intros x F; contradiction| |exact Formula].
 intro x; unfold trace_footprint; cbn; intuition congruence.
Qed.
Example no_solver_symbolic_binder_exact :mixed_meaning no_pred read_nl source_trace_valuation[]initialized_unknown_world
 (compile_seeded_source no_solver owned_predicate_context[Sym 0]binder_read_template 17)(fun x=>x=1).
Proof. apply binder_symbolic_compiles_exactly,no_solver_sound. Qed.
Example ground_checker_canonical_binder_exact :mixed_meaning no_pred read_nl predicate_zero_valuation[]initialized_unknown_world
 (compile_seeded_source ground_checker owned_predicate_context[Lit 1]binder_read_template 0)(fun x=>x=1).
Proof.
 apply(proj2(@binder_full_canonical_exchange no_pred read_nl source_trace_valuation predicate_zero_valuation ground_checker no_solver
 initialized_unknown_world(fun x=>x=1)ground_checker_sound no_solver_sound)).
 split; [exact no_solver_symbolic_binder_exact|intros x H; exact H].
Qed.
