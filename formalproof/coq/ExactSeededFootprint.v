From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 BoundReadExpressions ReadArguments GroupedReadArguments ArgumentCoverage MixedAssertions GuardedResourceViews ResourceCaseAlgebra
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 RefiningLoad RefiningArguments SeededReadCaseExpansion SeededReadCompilation ExpressionReadFootprint ArgumentReadFootprint
 ExactArgumentFootprint BoundValueReadTrace ResolvedReadTrace ReadCaseValueTrace.
Import ListNotations.
Set Implicit Arguments.
Theorem source_seeded_case_exact_footprint pred nl rho check context w c start logical private reads :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->read_case_scoped 0 c ->
 Forall storage_resource(h(freeze context)) ->read_spine_storage(read_case_spine c) ->
 argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 case_value_trace pred nl rho[]w c logical reads ->heap_meaning pred rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)(trace_footprint(fun x=>logical x \/private x)reads) /\
 subperm(trace_footprint(fun x=>logical x \/private x)reads)(wperm w).
Proof.
 intros Sound Model State Vars Scope PrivateShape ExplicitShape Locals Source Private SubPrivate SubSource Apart.
 apply case_value_trace_arguments in Source as[values[ValueTrace Result]].
 assert(argument_reads rho[]w(read_case_arguments c)values reads)as Trace.
 { apply(@argument_reads_value_environment (read_case_arguments c)rho[]w values reads(read_case_arguments_scoped Scope)),ValueTrace. }
 pose proof(arguments_length(argument_value_reads_erases ValueTrace))as Length.
 set(rho1:=env_valuation start rho values).
 assert(agrees_below start rho rho1)as Ag1 by(apply env_valuation_agrees).
 assert(terms_denote rho1(read_seed_parameters c start)=values)as Values.
 { unfold read_seed_parameters; rewrite Length; apply fresh_read_parameters_realize. }
 rewrite <-Values in Result.
 destruct(@read_case_seed_complete c(read_seed_parameters c start)pred nl rho1 w logical Result)as[rs[Run[Tests Heap]]].
 assert(models pred nl rho1 context w)as Model1 by(apply(@snapshot_agree pred nl rho rho1(freeze context)w(bounded_agreement State Ag1)); exact Model).
 assert(heap_meaning pred rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree pred rho rho1(h(freeze context))(bounded_agreement(bound_h State)Ag1)); exact Private).
 assert(production_frame pred rho1 context w rs)as Frame by(exists private,logical; auto).
 assert(models pred nl rho1(add_resources context rs)w)as Augmented by(apply produce_resources_sound; assumption).
 pose proof(@prepared_read_seed_bounded c start rs Run)as Resources.
 assert(start<=read_seed_next c start)as Le by(unfold read_seed_next; lia).
 assert(bounded_state(read_seed_next c start)(add_resources context rs))as Bound by
 (apply add_resources_bounded; [exact(@below_mono start _ _ Le State)|exact Resources]).
 assert(argument_reads rho1[]w(read_case_arguments c)values reads)as Trace1.
 { eapply argument_reads_agree; [exact Trace|intros x F; contradiction|rewrite read_case_arguments_vars; exact Vars|exact Ag1]. }
 assert(Forall storage_resource(h(freeze(add_resources context rs))))as Shape.
 { change(Forall storage_resource(rs++h(freeze context))); apply Forall_app; split; [eapply read_spine_seed_storage; eassumption|exact PrivateShape]. }
 assert(heap_meaning pred rho1(h(freeze(add_resources context rs)))(wmem w)(fun x=>logical x \/private x))as Base.
 { apply resource_heap_append; exists logical,private; split; [exact Apart|]. split; [intro x; reflexivity|auto]. }
 assert(subperm(fun x=>logical x \/private x)(wperm w))as SubBase by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 destruct(@refining_arguments_exact_footprint(read_case_arguments c)pred nl rho1 check(add_resources context rs)w[](read_seed_next c start)values reads
 (fun x=>logical x \/private x)Sound Augmented Bound ltac:(intros x F; contradiction)
 ltac:(rewrite read_case_arguments_vars; exact(@below_mono start _ _ Le Vars))Shape Locals Trace1 Base SubBase)
 as[rho2[path[Ag2[Member[Holds[Out[PathValues Full]]]]]]].
 assert(terms_denote rho2(read_seed_parameters c start)=values)as SeedValues.
 { rewrite <-(@terms_agree rho1 rho2(read_seed_parameters c start)(bounded_agreement(fresh_read_parameters_bounded start(length(read_case_arguments c)))Ag2)); exact Values. }
 assert(In(rs,path)(expand_seeded_read_case check context c start))as Seeded.
 { unfold expand_seeded_read_case,prepare_read_seed; rewrite Run; apply in_map,Member. }
 split.
 - apply close_seeded_paths_member; exists rs,path; split; [exact Seeded|].
   apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path _ State Vars Seeded).
   exists rho2; split; [intros x H; rewrite Ag2; [apply Ag1,H|lia]|]. split; [exact Full|].
   split; [rewrite SeedValues,<-Values; exact Tests|]. split; [rewrite PathValues,SeedValues; reflexivity|exact Holds].
 - intros x[Old|Read]; [apply SubBase,Old|].
   pose proof(argument_reads_owned Trace)as Owned; apply Forall_forall with(x:=x)in Owned; assumption.
Qed.
(* Closed seeded paths quote heap meanings, so their permissions are extensional
   even when arbitrary predicate interpretations are not assumed extensional. *)
Theorem compiled_seeded_case_permission_equivalent pred nl rho w check context c start p q :
 bounded_state start context ->below start(read_case_vars c) ->(forall x,p x <->q x) ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)p ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)q.
Proof.
 intros State Vars Equal Formula; apply close_seeded_paths_member in Formula as[rs[path[Member Formula]]].
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path p State Vars Member)in Formula.
 destruct Formula as[rho'[Agree[Heap Tests]]].
 apply close_seeded_paths_member; exists rs,path; split; [exact Member|].
 apply(@closed_seeded_path_meaning pred nl rho w check context c start rs path q State Vars Member).
 exists rho'; split; [exact Agree|]. split; [eapply heap_footprint_equivalent; eassumption|exact Tests].
Qed.
