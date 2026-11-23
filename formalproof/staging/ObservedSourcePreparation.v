From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation SeededReadCompilation MixedProduction AutomaticSeededProduction.
From HybridQCP Require Import TaggedPreparedProduction.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedProduction.
From HybridQCP Require Import TaggedReadPartition TaggedRecursiveArguments TaggedPreparedConsume CheckedArgumentExposure TracedReadReflection ReadTraceDeterminism BoundReadExpressions ReadArguments ArgumentCoverage ExposedArgumentFootprint RefiningDelta.
From HybridQCPWork Require Import ObservedReadPartition.
From HybridQCP Require Import TaggedPredicatePreparation ProductionPartition ReadResourceSeeds TracedHeapOrigin ResourceProduction ElaborationClosure SourceArgumentCompilation SharedResourceCompilation GroupedReadArguments ResourceCaseAlgebra.
From HybridQCPWork Require Import ObservedArguments.
Theorem prepare_recursive_arguments_observed fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s w tags start logical private total env es values reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->map snd tags=h(freeze s) ->
 below start(terms_vars env) ->below start(arguments_vars es) ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side true tags)(wmem w)logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(partition_side false tags)(wmem w)private ->
 disjoint logical private ->joins logical private total ->subperm total(wperm w) ->
 argument_reads rho env w es values reads ->
 (forall next out paths ll v,In v ll ->In v(snd(K next out paths ll))) ->
 prepare_tagged_recursive_arguments fuel check actual_check table nl s tags env es start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho1 next checked unfolded_tags ll lf rho2 pair,
 agrees_below start rho rho1 /\start<=next /\bounded_state next checked /\
 models(recursive_read_predicates check table nl)nl rho1 checked w /\heap_wf(freeze checked) /\
 map snd unfolded_tags=h(freeze checked) /\
 heap_meaning(recursive_read_predicates check table nl)rho1(partition_side true unfolded_tags)(wmem w)logical /\
 heap_meaning(recursive_read_predicates check table nl)rho1(partition_side false unfolded_tags)(wmem w)private /\
 K next checked(tagged_argument_paths unfolded_tags(expand_refining_arguments actual_check checked env es next))ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 agrees_below start rho rho2 /\agrees_below next rho1 rho2 /\
 In pair(tagged_argument_paths unfolded_tags(expand_refining_arguments actual_check checked env es next)) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho2 w values reads logical private total pair /\
 observed_path_partition(recursive_read_predicates check table nl)rho2 w logical private total reads checked pair.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s w tags start logical private total env es values reads loc log K final
 Model Wf Bound Shape Env Vars L P D J Sub Trace Keep Run Valid.
 unfold prepare_tagged_recursive_arguments in Run.
 assert(forall next tags out ll v,In v ll ->In v(snd(check_argument_exposure(recursive_read_predicates check table nl)out env es loc ll
 (fun checked logs=>K next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked env es next))logs))))as KeepTail.
 { intros next tags1 out ll; apply check_argument_exposure_keeps; intros checked logs; apply Keep. }
 destruct(@unfold_tagged_predicates_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho s w tags start logical private total log _ final Model Wf Bound Shape L P D J Sub KeepTail Run Valid)
 as(rho1 & next & out & tags1 & local_log & local_final & A1 & Le & B1 & M1 & W1 & Shape1 & L1 & P1 & H1 & Step & V1 & V2).
 assert(argument_reads rho1 env w es values reads)as Trace1 by(eapply argument_reads_agree; eassumption).
 destruct(@checked_arguments_observed_partition(recursive_read_predicates check table nl)nl rho1 actual_check out w tags1 env es next logical private total
 values reads loc local_log(fun checked logs=>K next checked(tagged_argument_paths tags1(expand_refining_arguments actual_check checked env es next))logs)local_final
 ActualSound M1 B1 Shape1(@below_mono start next _ Le Env)(@below_mono start next _ Le Vars)L1 P1 D J Sub Trace1
 ltac:(intros checked logs; apply Keep)Step V2)
 as(checked & ll & rho2 & path & Freeze & KRun & Vll & A2 & Member & Result & Observed).
 exists rho1,next,checked,tags1,ll,local_final,rho2,(path,read_result_tags tags1(h(freeze(refined_context path)))).
 split; [exact A1|]; split; [exact Le|]; split; [unfold bounded_state; rewrite Freeze; exact B1|].
 split; [unfold models; rewrite Freeze; exact M1|]; split; [rewrite Freeze; exact W1|].
 split; [rewrite Freeze; exact Shape1|]; split; [exact L1|]; split; [exact P1|].
 split; [exact KRun|]; split; [exact Vll|]; split; [exact V2|]; split.
 - intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt).
 - split; [exact A2|]; split; [unfold tagged_argument_paths; apply in_map_iff; exists path; auto|split; [exact Result|exact Observed]].
Qed.
Theorem prepare_seeded_case_observed fuel check actual_check table nl demand checker :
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
 prepare_tagged_seeded_case fuel check actual_check table nl context c start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rs rho2 next checked tags ll lf rho3 pair,
 prepare_read_seed c start=Some rs /\agrees_below start rho rho3 /\read_seed_next c start<=next /\bounded_state next checked /\
 models(recursive_read_predicates check table nl)nl rho2 checked w /\heap_wf(freeze checked) /\
 K rs next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next))ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In pair(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next)) /\
 seeded_case_checks nl rho3 w c start(fst pair) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho3 w values reads logical private(union_perm logical private)pair /\
 heap_meaning(recursive_read_predicates check table nl)rho3 rs(wmem w)logical /\
 observed_path_partition(recursive_read_predicates check table nl)rho3 w logical private(union_perm logical private)reads checked pair.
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
 unfold prepare_tagged_seeded_case in Run; change(prepare_read_seed c start=Some rs)in Seed; rewrite Seed in Run.
 destruct(@prepare_recursive_arguments_observed fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1(add_resources context rs)w(seed_resource_tags rs(h(freeze context)))(read_seed_next c start)logical private(union_perm logical private)
 [](read_case_arguments c)values reads loc log(fun next checked paths ll=>K rs next checked paths ll)final
 Augmented AugWf Bound(seed_tags_erasure rs(h(freeze context)))ltac:(intros x F; contradiction)
 ltac:(rewrite read_case_arguments_vars; exact(@below_mono start _ _ Le Vars))
 ltac:(rewrite seed_tags_logical; exact Heap)ltac:(rewrite seed_tags_private; exact Private1)Apart ltac:(intro x; reflexivity)SubBase Trace1
 ltac:(intros; apply Keep; assumption)Run Valid)
 as(rho2 & next & checked & tags & ll & lf & rho3 & pair & A2 & Le2 & B2 & M2 & W2 & Shape2 & L2 & P2 & KRun & Vll & Vlf & A3 & A32 & Member & Result3 & Observed3).
 assert(terms_denote rho3(read_seed_parameters c start)=values)as SeedValues.
 { rewrite <-(@terms_agree rho1 rho3(read_seed_parameters c start)(bounded_agreement(fresh_read_parameters_bounded start(length(read_case_arguments c)))A3)); exact Values. }
 exists rs,rho2,next,checked,tags,ll,lf,rho3,pair; split; [exact Seed|]; split.
 - intros x Lt; rewrite(A3 x ltac:(lia)); exact(Ag1 x Lt).
 - split; [exact Le2|]; split; [exact B2|]; split; [exact M2|]; split; [exact W2|].
   split; [exact KRun|]; split; [exact Vll|]; split; [exact Vlf|]; split; [exact Member|]; split.
   + destruct pair as[path final_tags]; cbn in Result3; destruct Result3 as[Holds[M3[PathValues Rest]]].
     change(seeded_case_checks nl rho3 w c start path).
     split; [rewrite SeedValues,<-Values; exact Tests|]; split; [rewrite PathValues,SeedValues; reflexivity|exact Holds].
   + split; [exact Result3|].
     split; [|exact Observed3].
     apply(@heap_agree(recursive_read_predicates check table nl)rho1 rho3 rs(bounded_agreement Resources A3)); exact Heap.
Qed.
Theorem prepare_source_observed fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private reads loc log K final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->
 prepare_tagged_source fuel check actual_check table nl context env f start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists cases origin c rs rho' next checked tags ll lf values pair,
 automatic_read_source_cases env f start=Some(cases,origin) /\In c cases /\prepare_read_seed c origin=Some rs /\
 agrees_below start rho rho' /\
 K c rs next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next))ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In pair(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next)) /\
 heap_wf(freeze(refined_context(fst pair))) /\
 seeded_case_checks nl rho' w c origin(fst pair) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho' w values reads logical private(union_perm logical private)pair /\
 observed_path_partition(recursive_read_predicates check table nl)rho' w logical private(union_perm logical private)reads checked pair.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads loc log K final
 Model Wf State Env Vars Trace Private SubPrivate SubSource Apart Keep Run Valid.
 unfold prepare_tagged_source in Run; destruct(automatic_read_source_cases env f start)as[[cases origin]|]eqn:Normalized; [|discriminate].
 destruct(@automatic_read_cases_bounded env f start cases origin Env Vars Normalized)as[Le[Bounds Scopes]].
 assert(exists original,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical original /\
 same_read_addresses reads original)as Source by(exists reads; split; [exact Trace|apply same_read_addresses_refl]).
 apply(@automatic_source_address_sets(recursive_read_predicates check table nl)nl rho env f start cases origin w logical reads Env Vars Normalized)in Source.
 destruct Source as(rho1 & c & values & case_reads & Agree & Member & CaseTrace & CaseMeaning & Same).
 pose proof(@trace_footprint_same_addresses(fun x=>logical x \/private x)reads case_reads Same)as Foot.
 assert(models(recursive_read_predicates check table nl)nl rho1 context w)as Model1 by
 (apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho rho1(freeze context)w(bounded_agreement State Agree)); exact Model).
 assert(heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze context))(wmem w)private)as Private1 by
 (apply(@heap_agree(recursive_read_predicates check table nl)rho rho1(h(freeze context))(bounded_agreement(bound_h State)Agree)); exact Private).
 destruct(@prepare_source_cases_member(recursive_read_predicates check table nl)nl
 (fun c ll=>prepare_tagged_seeded_case fuel check actual_check table nl context c origin loc ll(K c))cases c log final
 ltac:(intros c' logs; apply prepare_tagged_seeded_case_keeps,Keep)Member Run Valid)as[before[after[CaseRun CaseValid]]].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member].
 destruct(@prepare_seeded_case_observed fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 context w c origin logical private values case_reads loc before(K c)after Model1 Wf(@below_mono start origin _ Le State)Bounds
 CaseTrace CaseMeaning Private1 SubPrivate SubSource Apart(Keep c)CaseRun CaseValid)
 as(rs & rho2 & next & checked & tags & ll & lf & rho3 & pair & Seed & Agree3 & Le3 & Bound3 & Model3 & Wf3 & KRun & Vl & Vf & Path & Tests & Result & SeedHeap & Observed).
 exists cases,origin,c,rs,rho3,next,checked,tags,ll,lf,values,pair; split; [reflexivity|]; split; [exact Member|]; split; [exact Seed|]; split.
 - intros x Lt; rewrite(Agree3 x ltac:(lia)); exact(Agree x Lt).
 - split; [exact KRun|]; split; [exact Vl|]; split; [exact Vf|]; split; [exact Path|]; split; [eapply tagged_prepared_path_wf; eassumption|]; split; [exact Tests|].
   split.
   + eapply tagged_path_same_reads; [intro x; symmetry; apply Same|exact Result].
   + eapply observed_path_same_reads; [intro x; symmetry; apply Same|exact Observed].
Qed.

