From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments RefiningLoad MixedAssertions ReadSourceAssertions AutomaticSeededSource
 SourceValueReadTrace SourceCompilationCharacterization PreparedReadTrace RecursiveReadPredicates ReadPredicateDeclarations.
Import ListNotations.
Set Implicit Arguments.
Theorem source_compilation_environment_exchange pred nl rho1 rho2 check1 check2 context w env1 env2 f start1 start2 owned :
 symcheck_sound check1 ->symcheck_sound check2 ->models pred nl rho1 context w ->models pred nl rho2 context w ->
 bounded_state start1 context ->bounded_state start2 context ->
 below start1(terms_vars env1) ->below start2(terms_vars env2) ->below start1(read_formula_vars f) ->below start2(read_formula_vars f) ->
 read_formula_scoped(length env1)f ->read_formula_scoped(length env2)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context env1 f start1 ->seeded_source_coverage context env2 f start2 ->
 map(denote rho1)env1=map(denote rho2)env2 ->agree_on(read_formula_vars f)rho1 rho2 ->
 agree_on(flat_map resource_vars(h(freeze context)))rho1 rho2 ->
 ((mixed_meaning pred nl rho1[]w(compile_seeded_source check1 context env1 f start1)owned /\subperm owned(wperm w)) <->
 (mixed_meaning pred nl rho2[]w(compile_seeded_source check2 context env2 f start2)owned /\subperm owned(wperm w))).
Proof.
 intros Sound1 Sound2 Model1 Model2 State1 State2 Env1 Env2 Vars1 Vars2 Scope1 Scope2 Shape Coverage1 Coverage2 Values Agree HeapAgree.
 rewrite(@source_compilation_exact_characterization pred nl rho1 check1 context w env1 f start1 owned Sound1 Model1 State1 Env1 Vars1 Scope1 Shape Coverage1).
 rewrite(@source_compilation_exact_characterization pred nl rho2 check2 context w env2 f start2 owned Sound2 Model2 State2 Env2 Vars2 Scope2 Shape Coverage2).
 split; intros[logical[private[reads[Source[Private Rest]]]]]; exists logical,private,reads; split.
 - rewrite Values in Source; eapply source_value_trace_agree; eassumption.
 - split; [apply(@heap_agree pred rho1 rho2(h(freeze context))HeapAgree),Private|exact Rest].
 - rewrite <-Values in Source; eapply source_value_trace_agree; [intros x Member; symmetry; apply Agree,Member|exact Source].
 - split; [apply(@heap_agree pred rho1 rho2(h(freeze context))HeapAgree),Private|exact Rest].
Qed.
Theorem closed_source_canonical_compilation pred nl rho canonical check actual_check w args f start owned :
 symcheck_sound check ->symcheck_sound actual_check ->below start(terms_vars args) ->below 0(read_formula_vars f) ->
 read_formula_scoped(length args)f ->
 seeded_source_coverage owned_predicate_context(map Lit(terms_denote rho args))f 0 ->
 seeded_source_coverage owned_predicate_context args f start ->
 ((mixed_meaning pred nl canonical[]w(compile_seeded_source check owned_predicate_context(map Lit(terms_denote rho args))f 0)owned /\subperm owned(wperm w)) <->
 (mixed_meaning pred nl rho[]w(compile_seeded_source actual_check owned_predicate_context args f start)owned /\subperm owned(wperm w))).
Proof.
 intros Sound ActualSound Args Closed Scope CanonicalCoverage ActualCoverage.
 apply source_compilation_environment_exchange.
 - exact Sound.
 - exact ActualSound.
 - apply owned_predicate_context_model.
 - apply owned_predicate_context_model.
 - intros x F; contradiction.
 - intros x F; contradiction.
 - apply literal_arguments_bounded.
 - exact Args.
 - exact Closed.
 - apply(@below_mono 0 start); [lia|exact Closed].
 - rewrite length_map; unfold terms_denote; rewrite length_map; exact Scope.
 - exact Scope.
 - constructor.
 - exact CanonicalCoverage.
 - exact ActualCoverage.
 - change(terms_denote canonical(map Lit(terms_denote rho args))=terms_denote rho args); apply literal_parameters_denote.
 - intros x Member; specialize(Closed x Member); lia.
 - intros x F; contradiction.
Qed.
