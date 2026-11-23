From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 BoundReadExpressions ReadArguments GroupedReadArguments ArgumentCoverage MixedAssertions GuardedResourceViews ResourceCaseAlgebra
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 RefiningLoad RefiningArguments SeededReadCaseExpansion SeededReadCompilation ExpressionReadFootprint ArgumentReadFootprint
 ExposedArgumentFootprint ReadAddressExposure BoundValueReadTrace ResolvedReadTrace ReadCaseValueTrace.
Import ListNotations.
Set Implicit Arguments.
Definition seeded_case_trace_exposed rho context c start (logical private:permission) values reads :=
 match prepare_read_seed c start with
 |Some rs=>trace_addresses_exposed (env_valuation start rho values)(rs++h(freeze context))(fun x=>logical x \/private x)reads
 |None=>False end.
Theorem seeded_case_exposed_exact_footprint pred nl rho check context w c start logical private values reads :
 symcheck_sound check ->models pred nl rho context w ->bounded_state start context ->below start(read_case_vars c) ->
 seeded_case_trace_exposed rho context c start logical private values reads ->
 argument_locals_covered(gamma(freeze context))[](read_case_arguments c) ->
 argument_reads rho[]w(read_case_arguments c)values reads ->read_case_values pred nl w c values logical ->heap_meaning pred rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 mixed_meaning pred nl rho[]w(compile_seeded_case check context c start)(trace_footprint(fun x=>logical x \/private x)reads) /\
 subperm(trace_footprint(fun x=>logical x \/private x)reads)(wperm w).
Proof.
 intros Sound Model State Vars Exposure Locals Trace Result Private SubPrivate SubSource Apart.
 pose proof(arguments_length(argument_reads_erases Trace))as Length.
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
 assert(trace_addresses_exposed rho1(h(freeze(add_resources context rs)))(fun x=>logical x \/private x)reads)as Exposed.
 { unfold seeded_case_trace_exposed,prepare_read_seed in Exposure; rewrite Run in Exposure; exact Exposure. }
 assert(heap_meaning pred rho1(h(freeze(add_resources context rs)))(wmem w)(fun x=>logical x \/private x))as Base.
 { apply resource_heap_append; exists logical,private; split; [exact Apart|]. split; [intro x; reflexivity|auto]. }
 assert(subperm(fun x=>logical x \/private x)(wperm w))as SubBase by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 destruct(@refining_arguments_exposed_footprint(read_case_arguments c)pred nl rho1 check(add_resources context rs)w[](read_seed_next c start)values reads
 (fun x=>logical x \/private x)Sound Augmented Bound ltac:(intros x F; contradiction)
 ltac:(rewrite read_case_arguments_vars; exact(@below_mono start _ _ Le Vars))Exposed Locals Trace1 Base SubBase)
 as[rho2[path[Ag2[Member[Holds[Out[PathValues[Full Seen]]]]]]]].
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
