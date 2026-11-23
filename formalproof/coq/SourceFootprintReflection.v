From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes QuantifiedAssertions QuantifiedSupport
 ProductionBinders ResourceProduction BoundReadExpressions ReadArguments MixedAssertions ResourceCaseAlgebra
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 SeededReadCaseExpansion SeededReadCompilation AutomaticSeededSource ExpressionReadFootprint ArgumentReadFootprint
 SeededFootprintReflection BoundValueReadTrace ResolvedReadTrace SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace.
Import ListNotations.
Set Implicit Arguments.
Theorem compiled_seeded_case_value_trace pred nl rho check context w c start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->
 read_case_scoped 0 c ->mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)owned ->subperm owned(wperm w) ->
 exists logical private reads,case_value_trace pred nl rho[]w c logical reads /\
 heap_meaning pred rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 (forall x,owned x <->logical x \/private x \/In x reads).
Proof.
 intros Sound Context State Vars Scope Formula Sub.
 destruct(@compiled_seeded_case_exact_trace pred nl rho check context w c start owned Sound Context State Vars Formula Sub)
 as[rho'[rs[path[base[reads[Agree[Seed[Member[Base[Trace[Conditions Equal]]]]]]]]]]].
 apply resource_heap_append in Base as[explicit[private[Apart[Join[Explicit Private]]]]].
 destruct(proj1(@read_case_seed_meaning c(read_seed_parameters c start)rs pred nl rho' w explicit Seed)
   (conj Conditions Explicit))as[logical[Logical Case]].
 assert(argument_reads rho[]w(read_case_arguments c)(terms_denote rho'(read_seed_parameters c start))reads)as Original.
 { eapply argument_reads_agree; [exact Trace| | |].
   - intros x F; contradiction.
   - rewrite read_case_arguments_vars; exact Vars.
   - intros x Lt; symmetry; apply Agree,Lt. }
 exists logical,private,reads; split.
 - apply case_value_trace_arguments; exists(terms_denote rho'(read_seed_parameters c start)); split; [|exact Case].
   apply(@argument_reads_value_environment (read_case_arguments c)rho[]w _ reads(read_case_arguments_scoped Scope)),Original.
 - split.
   + apply(@heap_agree pred rho rho'(h(freeze context))(bounded_agreement(bound_h State)Agree)),Private.
   + split; [intros x L P; apply(Apart x); [apply Logical,L|exact P]|].
     intro x; rewrite(Equal x); unfold trace_footprint; rewrite(Join x),(Logical x); tauto.
Qed.
Theorem compiled_seeded_source_exact_footprint pred nl rho check context w env f start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned ->subperm owned(wperm w) ->
 exists logical private reads,
 source_value_trace pred nl rho(map(denote rho)env)w f logical reads /\
 heap_meaning pred rho(h(freeze context))(wmem w)private /\disjoint logical private /\
 (forall x,owned x <->logical x \/private x \/In x reads).
Proof.
 intros Sound Context State Env Vars Formula Sub.
 destruct(automatic_read_source_cases env f start)as[[cases next]|]eqn:Generated.
 - apply(@compiled_seeded_source_cases pred nl rho w check context env f start cases next owned Env Vars Generated)in Formula.
   destruct Formula as[rho1[Agree[c[Member Formula]]]].
   destruct(@automatic_read_cases_bounded env f start cases next Env Vars Generated)as[Le[Bounds Scopes]].
   apply Forall_forall with(x:=c)in Bounds; [|exact Member]. apply Forall_forall with(x:=c)in Scopes; [|exact Member].
   assert(models pred nl rho1 context w)as Context1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Context).
   destruct(@compiled_seeded_case_value_trace pred nl rho1 check context w c next owned
     Sound Context1(@below_mono start next _ Le State)Bounds Scopes Formula Sub)as[logical[private[actual[CT[Private[Apart Equal]]]]]].
   apply case_value_trace_arguments in CT as[values[Trace Meaning]].
   assert(exists original,source_value_trace pred nl rho(map(denote rho)env)w f logical original /\same_read_addresses actual original)as Source.
   { apply(@automatic_source_address_sets pred nl rho env f start cases next w logical actual Env Vars Generated).
     exists rho1,c,values,actual; split; [exact Agree|]. split; [exact Member|]. split.
     - apply(@argument_reads_value_environment (read_case_arguments c)rho1[]w values actual(read_case_arguments_scoped Scopes)),Trace.
     - split; [exact Meaning|apply same_read_addresses_refl]. }
   destruct Source as[original[Source Same]].
   exists logical,private,original; split; [exact Source|]. split.
   + apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)),Private.
   + split; [exact Apart|]. intro x; rewrite(Equal x),(Same x); reflexivity.
 - unfold compile_seeded_source in Formula; rewrite Generated in Formula; destruct Formula as[F Empty]; contradiction.
Qed.
Theorem compiled_source_has_no_unread_extra_permission pred nl rho check context w env f start owned :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 mixed_meaning pred nl rho[]w(compile_seeded_source check context env f start)owned ->subperm owned(wperm w) ->
 exists logical private reads,source_value_trace pred nl rho(map(denote rho)env)w f logical reads /\
 heap_meaning pred rho(h(freeze context))(wmem w)private /\
 (forall x,owned x ->~logical x ->~private x ->In x reads).
Proof.
 intros Sound Context State Env Vars Formula Sub.
 destruct(@compiled_seeded_source_exact_footprint pred nl rho check context w env f start owned Sound Context State Env Vars Formula Sub)
 as[logical[private[reads[Source[Private[Apart Exact]]]]]].
 exists logical,private,reads; split; [exact Source|]. split; [exact Private|].
 intros x Own L P; apply(Exact x)in Own; tauto.
Qed.
