From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport ProductionBinders
 BoundReadExpressions ReadArguments ArgumentCoverage RefiningLoad MixedAssertions GuardedResourceViews
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadCompilation AutomaticSeededSource ExpressionReadFootprint ArgumentReadFootprint
 BoundValueReadTrace ResolvedReadTrace SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace ExactSeededFootprint ExposedSeededFootprint SourceExposureCoverage.
Import ListNotations.
Set Implicit Arguments.
Theorem source_exposed_exact_footprint pred nl rho check context w env f start logical private reads :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 source_exposure_coverage pred nl context env f start ->
 source_value_trace pred nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning pred rho(h(freeze context))(wmem w)private ->subperm private(wperm w) ->
 subperm logical(wperm w) ->disjoint logical private ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)(trace_footprint(fun x=>logical x \/private x)reads) /\
 subperm(trace_footprint(fun x=>logical x \/private x)reads)(wperm w).
Proof.
 intros Sound Context State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart.
 destruct(@scoped_source_has_read_cases env f start Scope)as[cases[next Generated]].
 destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
 assert(exists original,source_value_trace pred nl rho(map(denote rho)env)w f logical original /\same_read_addresses reads original)as Original.
 { exists reads; split; [exact Source|apply same_read_addresses_refl]. }
 apply(@automatic_source_address_sets pred nl rho env f start cases next w logical reads Env Vars Generated)in Original.
 destruct Original as[rho1[c[values[actual[Agree[Member[Trace[Meaning Same]]]]]]]].
 assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
 assert(heap_meaning pred rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private).
 unfold source_exposure_coverage in Coverage; rewrite Generated in Coverage.
 apply Forall_forall with(x:=c)in Coverage; [|exact Member]. destruct Coverage as[Exposure Locals].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
 assert(seeded_case_trace_exposed rho1 context c next logical private values actual)as Exposed.
 { apply Exposure with(w:=w); [exact(@below_mono start next _ Le State)|exact Trace|exact Meaning|exact Private1]. }
 destruct(@seeded_case_exposed_exact_footprint pred nl rho1 check context w c next logical private values actual Sound Context1
 (@below_mono start next _ Le State)Bounds Exposed Locals Trace Meaning Private1 SubPrivate SubSource Apart)as[Formula Sub].
 assert(forall x,trace_footprint(fun x=>logical x \/private x)actual x <->trace_footprint(fun x=>logical x \/private x)reads x)as Equal.
 { intro x; unfold trace_footprint; rewrite(Same x); reflexivity. }
 split.
 - apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next _ Env Vars Generated).
   exists rho1; split; [exact Agree|]. exists c; split; [exact Member|].
   eapply compiled_seeded_case_permission_equivalent; [exact(@below_mono start next _ Le State)|exact Bounds|exact Equal|exact Formula].
 - intros x Own; apply Sub,Equal,Own.
Qed.
Theorem source_exposed_compilation pred nl rho check context w env f start logical private :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->read_formula_scoped(length env)f ->
 source_exposure_coverage pred nl context env f start ->
 read_source_meaning pred nl rho(map(denote rho)env)w f logical ->
 heap_meaning pred rho(h(freeze context))(wmem w)private ->subperm private(wperm w) ->
 subperm logical(wperm w) ->disjoint logical private ->
 exists owned,mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned /\subperm owned(wperm w).
Proof.
 intros Sound Model State Env Vars Scope Coverage Source Private SubPrivate SubSource Apart.
 destruct(@source_meaning_has_value_trace f pred nl rho(map(denote rho)env)w logical Source)as[reads Trace].
 exists(trace_footprint(fun x=>logical x \/private x)reads); eapply source_exposed_exact_footprint; eassumption.
Qed.
