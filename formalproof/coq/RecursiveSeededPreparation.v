From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume ResourceProduction
 QuantifiedAssertions QuantifiedSupport ProductionBinders ElaborationClosure SourceArgumentCompilation SharedResourceCompilation
 BoundReadExpressions ReadArguments GroupedReadArguments ArgumentCoverage MixedAssertions GuardedResourceViews ResourceCaseAlgebra
 ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases ReadCaseArguments ReadResourceSeeds ReadSeedParameters
 RefiningLoad RefiningArguments SeededReadCaseExpansion ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure
 ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax
 SourceExposureCoverage RecursiveArgumentPreparation.
Import ListNotations.
Set Implicit Arguments.
Definition prepare_recursive_seeded_case fuel check actual_check table nl context c start loc log K :=
 match prepare_read_seed c start with
 |None=>(false,log)
 |Some rs=>prepare_recursive_arguments fuel check actual_check table nl(add_resources context rs)[](read_case_arguments c)
   (read_seed_next c start)loc log(fun next checked paths ll=>K rs next checked paths ll)
 end.
Theorem prepare_recursive_seeded_case_keeps fuel check actual_check table nl context c start loc log K :
 (forall rs next checked paths ll v,In v ll ->In v(snd(K rs next checked paths ll))) ->forall v,In v log ->
 In v(snd(prepare_recursive_seeded_case fuel check actual_check table nl context c start loc log K)).
Proof.
 intros Keep v Member; unfold prepare_recursive_seeded_case; destruct(prepare_read_seed c start).
 - apply prepare_recursive_arguments_keeps; [intros; apply Keep; assumption|exact Member].
 - exact Member.
Qed.
Theorem prepare_recursive_seeded_case_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w c start logical private values reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->below start(read_case_vars c) ->
 argument_reads rho[]w(read_case_arguments c)values reads ->read_case_values(recursive_read_predicates check table nl)nl w c values logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall rs next checked paths ll v,In v ll ->In v(snd(K rs next checked paths ll))) ->
 prepare_recursive_seeded_case fuel check actual_check table nl context c start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rs rho2 next checked ll lf rho3 path,
 prepare_read_seed c start=Some rs /\agrees_below start rho rho3 /\read_seed_next c start<=next /\bounded_state next checked /\
 models(recursive_read_predicates check table nl)nl rho2 checked w /\heap_wf(freeze checked) /\
 K rs next checked(expand_refining_arguments actual_check checked[](read_case_arguments c)next)ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In path(expand_refining_arguments actual_check checked[](read_case_arguments c)next) /\
 models(recursive_read_predicates check table nl)nl rho3(refined_context path)w /\seeded_case_checks nl rho3 w c start path /\
 heap_meaning(recursive_read_predicates check table nl)rho3(h(freeze(refined_context path)))(wmem w)
 (trace_footprint(fun x=>logical x \/private x)reads) /\trace_addresses_visible rho3(h(freeze(refined_context path)))reads /\
 heap_meaning(recursive_read_predicates check table nl)rho3 rs(wmem w)logical.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w c start logical private values reads loc log K final
 Model Wf State Vars Trace Result Private SubPrivate SubSource Apart Keep Run Valid.
 pose proof(arguments_length(argument_reads_erases Trace))as Length.
 set(rho1:=env_valuation start rho values).
 assert(agrees_below start rho rho1)as Ag1 by apply env_valuation_agrees.
 assert(terms_denote rho1(read_seed_parameters c start)=values)as Values.
 { unfold read_seed_parameters; rewrite Length; apply fresh_read_parameters_realize. }
 rewrite <-Values in Result.
 destruct(@read_case_seed_complete c(read_seed_parameters c start)(recursive_read_predicates check table nl)nl rho1 w logical Result)
 as[rs[Seed[Tests Heap]]].
 assert(models(recursive_read_predicates check table nl)nl rho1 context w)as Model1 by
 (apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho rho1(freeze context)w(bounded_agreement State Ag1)); exact Model).
 assert(heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree(recursive_read_predicates check table nl)rho rho1(h(freeze context))(bounded_agreement(bound_h State)Ag1)); exact Private).
 assert(production_frame(recursive_read_predicates check table nl)rho1 context w rs)as Frame by(exists private,logical; auto).
 assert(models(recursive_read_predicates check table nl)nl rho1(add_resources context rs)w)as Augmented by(apply produce_resources_sound; assumption).
 assert(heap_wf(freeze(add_resources context rs)))as AugWf by exact Wf.
 pose proof(@prepared_read_seed_bounded c start rs Seed)as Resources.
 assert(start<=read_seed_next c start)as Le by(unfold read_seed_next; lia).
 assert(bounded_state(read_seed_next c start)(add_resources context rs))as Bound by
 (apply add_resources_bounded; [exact(@below_mono start _ _ Le State)|exact Resources]).
 assert(argument_reads rho1[]w(read_case_arguments c)values reads)as Trace1.
 { eapply argument_reads_agree; [exact Trace|intros x F; contradiction|rewrite read_case_arguments_vars; exact Vars|exact Ag1]. }
 assert(heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze(add_resources context rs)))(wmem w)(fun x=>logical x \/private x))as Base.
 { apply resource_heap_append; exists logical,private; split; [exact Apart|]. split; [intro x; reflexivity|auto]. }
 assert(subperm(fun x=>logical x \/private x)(wperm w))as SubBase by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 unfold prepare_recursive_seeded_case in Run; change(prepare_read_seed c start=Some rs)in Seed; rewrite Seed in Run.
 destruct(@prepare_recursive_arguments_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1(add_resources context rs)w(read_seed_next c start)(fun x=>logical x \/private x)[](read_case_arguments c)values reads loc log
 (fun next checked paths ll=>K rs next checked paths ll)final Augmented AugWf Bound ltac:(intros x F; contradiction)
 ltac:(rewrite read_case_arguments_vars; exact(@below_mono start _ _ Le Vars))Base SubBase Trace1
 ltac:(intros; apply Keep; assumption)Run Valid)
 as(rho2 & next & checked & ll & lf & rho3 & path & A2 & Le2 & B2 & M2 & W2 & H2 & KRun & Vll & Vlf & A3 & A32 & Member & Holds & M3 & PathValues & Full & Seen).
 assert(terms_denote rho3(read_seed_parameters c start)=values)as SeedValues.
 { rewrite <-(@terms_agree rho1 rho3(read_seed_parameters c start)(bounded_agreement(fresh_read_parameters_bounded start(length(read_case_arguments c)))A3)); exact Values. }
 exists rs,rho2,next,checked,ll,lf,rho3,path; split; [exact Seed|]. split.
 - intros x Lt; rewrite(A3 x ltac:(lia)); exact(Ag1 x Lt).
 - split; [exact Le2|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|].
   split; [exact KRun|]. split; [exact Vll|]. split; [exact Vlf|]. split; [exact Member|]. split; [exact M3|]. split.
   + split; [rewrite SeedValues,<-Values; exact Tests|]. split; [rewrite PathValues,SeedValues; reflexivity|exact Holds].
   + split; [exact Full|]. split; [exact Seen|].
     apply(@heap_agree(recursive_read_predicates check table nl)rho1 rho3 rs(bounded_agreement Resources A3)); exact Heap.
Qed.
