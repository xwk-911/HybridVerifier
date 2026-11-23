From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad MixedAssertions GuardedResourceViews
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadCompilation AutomaticSeededSource ExpressionReadFootprint ArgumentReadFootprint
 BoundValueReadTrace ResolvedReadTrace SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace ExactSeededFootprint.
Import ListNotations.
Set Implicit Arguments.
Theorem source_seeded_exact_footprint pred nl rho check context w env f start logical private reads :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 Forall storage_resource(h(freeze context)) ->seeded_source_coverage context env f start ->
 source_value_trace pred nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning pred rho(h(freeze context))(wmem w)private ->subperm private(wperm w) ->
 subperm logical(wperm w) ->disjoint logical private ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)(trace_footprint(fun x=>logical x \/private x)reads) /\
 subperm(trace_footprint(fun x=>logical x \/private x)reads)(wperm w).
Proof.
 intros Sound Context State Env Vars Scope PrivateShape Coverage Source Private SubPrivate SubSource Apart.
 destruct(@scoped_source_has_read_cases env f start Scope)as[cases[next Generated]].
 destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
 assert(exists original,source_value_trace pred nl rho(map(denote rho)env)w f logical original /\same_read_addresses reads original)as Original.
 { exists reads; split; [exact Source|apply same_read_addresses_refl]. }
 apply(@automatic_source_address_sets pred nl rho env f start cases next w logical reads Env Vars Generated)in Original.
 destruct Original as[rho1[c[values[actual[Agree[Member[Trace[Meaning Same]]]]]]]].
 assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(heap_meaning pred rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private).
 unfold seeded_source_coverage in Coverage; rewrite Generated in Coverage.
 apply Forall_forall with(x:=c)in Coverage; [|exact Member]. destruct Coverage as[Shape Locals].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
 assert(case_value_trace pred nl rho1[]w c logical actual)as Case.
 { apply case_value_trace_arguments; exists values; split; [|exact Meaning].
   apply(@argument_reads_value_environment (read_case_arguments c)rho1[]w values actual(read_case_arguments_scoped Scopes)),Trace. }
 destruct(@source_seeded_case_exact_footprint pred nl rho1 check context w c next logical private actual Sound Context1
 (@below_mono start next _ Le State)Bounds Scopes PrivateShape Shape Locals Case Private1 SubPrivate SubSource Apart)as[Formula Sub].
 assert(forall x,trace_footprint(fun x=>logical x \/private x)actual x <->trace_footprint(fun x=>logical x \/private x)reads x)as Equal.
 { intro x; unfold trace_footprint; rewrite(Same x); reflexivity. }
 split.
 - apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next _ Env Vars Generated).
   exists rho1; split; [exact Agree|]. exists c; split; [exact Member|].
   eapply compiled_seeded_case_permission_equivalent; [exact(@below_mono start next _ Le State)|exact Bounds|exact Equal|exact Formula].
 - intros x Own; apply Sub,Equal,Own.
Qed.
Theorem compiled_seeded_source_permission_equivalent pred nl rho w check context env f start p q :
 bounded_state start context ->below start(terms_vars env) ->below start(read_formula_vars f) ->(forall x,p x <->q x) ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)p ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)q.
Proof.
 intros State Env Vars Equal Formula.
 destruct(automatic_read_source_cases env f start)as[[cases next]|]eqn:Generated.
 - apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next p Env Vars Generated)in Formula.
   destruct Formula as[rho1[Agree[c[Member Formula]]]].
   destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
   apply Forall_forall with(x:=c)in Bounds; [|exact Member].
   apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next q Env Vars Generated).
   exists rho1; split; [exact Agree|]. exists c; split; [exact Member|].
   eapply compiled_seeded_case_permission_equivalent; [exact(@below_mono start next _ Le State)|exact Bounds|exact Equal|exact Formula].
 - unfold compile_seeded_source in Formula; rewrite Generated in Formula; destruct Formula as[F Empty]; contradiction.
Qed.
