From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation.
Import ListNotations.
Set Implicit Arguments.
Lemma tagged_path_same_reads pred nl rho w values a b logical private total pair :
 same_read_addresses a b ->tagged_argument_path_model pred nl rho w values a logical private total pair ->
 tagged_argument_path_model pred nl rho w values b logical private total pair.
Proof.
 intros Same Model; destruct pair as[path tags]; cbn in *.
 destruct Model as(Tests & Out & Values & Heap & Seen & Shape & L & P & D & J).
 assert(forall x,read_logical_permission logical total a x <->read_logical_permission logical total b x)as Logical.
 { intro x; unfold read_logical_permission,union_perm,read_added_permission; rewrite(Same x); reflexivity. }
 pose proof(@trace_footprint_same_addresses total a b Same)as Total.
 split; [exact Tests|]; split; [exact Out|]; split; [exact Values|]; split.
 - eapply heap_footprint_equivalent; [exact Total|exact Heap].
 - split.
   + unfold trace_addresses_visible in *; rewrite Forall_forall in *; intros x Member; apply Seen; apply(Same x); exact Member.
   + split; [exact Shape|]; split.
     * eapply heap_footprint_equivalent; [exact Logical|exact L].
     * split; [exact P|]; split.
       -- intros x Owned Private; apply(D x); [apply(Logical x); exact Owned|exact Private].
       -- intro x; rewrite <-(Total x),<-(Logical x); apply J.
Qed.
Definition prepare_tagged_source fuel check actual_check table nl context env f start loc log K :=
 match automatic_read_source_cases env f start with
 |None=>(false,log)
 |Some(cases,next)=>prepare_source_cases
 (fun c ll=>prepare_tagged_seeded_case fuel check actual_check table nl context c next loc ll(K c))cases log end.
Theorem prepare_tagged_source_keeps fuel check actual_check table nl context env f start loc log K :
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->forall v,In v log ->
 In v(snd(prepare_tagged_source fuel check actual_check table nl context env f start loc log K)).
Proof.
 intros Keep; unfold prepare_tagged_source; destruct(automatic_read_source_cases env f start)as[[cases next]|]; [|auto].
 apply prepare_source_cases_keeps; intros c ll; apply prepare_tagged_seeded_case_keeps,Keep.
Qed.
Lemma tagged_prepared_path_wf check checked tags env es next pair :
 heap_wf(freeze checked) ->In pair(tagged_argument_paths tags(expand_refining_arguments check checked env es next)) ->
 heap_wf(freeze(refined_context(fst pair))).
Proof.
 intros Wf Member; unfold tagged_argument_paths in Member; apply in_map_iff in Member as[path[<- Member]].
 cbn; pose proof(@refining_arguments_shell es check checked env next path Member)as Shell.
 rewrite Shell; exact Wf.
Qed.
Theorem prepare_tagged_source_sound fuel check actual_check table nl demand checker :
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
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho' w values reads logical private(union_perm logical private)pair.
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
 destruct(@prepare_tagged_seeded_case_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 context w c origin logical private values case_reads loc before(K c)after Model1 Wf(@below_mono start origin _ Le State)Bounds
 CaseTrace CaseMeaning Private1 SubPrivate SubSource Apart(Keep c)CaseRun CaseValid)
 as(rs & rho2 & next & checked & tags & ll & lf & rho3 & pair & Seed & Agree3 & Le3 & Bound3 & Model3 & Wf3 & KRun & Vl & Vf & Path & Tests & Result & SeedHeap).
 exists cases,origin,c,rs,rho3,next,checked,tags,ll,lf,values,pair; split; [reflexivity|]; split; [exact Member|]; split; [exact Seed|]; split.
 - intros x Lt; rewrite(Agree3 x ltac:(lia)); exact(Agree x Lt).
 - split; [exact KRun|]; split; [exact Vl|]; split; [exact Vf|]; split; [exact Path|]; split; [eapply tagged_prepared_path_wf; eassumption|]; split; [exact Tests|].
   eapply tagged_path_same_reads; [intro x; symmetry; apply Same|exact Result].
Qed.

Theorem prepare_tagged_source_from_meaning fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private loc log K final,
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 (forall c rs next checked paths ll v,In v ll ->In v(snd(K c rs next checked paths ll))) ->
 prepare_tagged_source fuel check actual_check table nl context env f start loc log K=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 exists cases origin c rs rho' next checked tags ll lf values pair,
 automatic_read_source_cases env f start=Some(cases,origin) /\In c cases /\prepare_read_seed c origin=Some rs /\
 agrees_below start rho rho' /\
 K c rs next checked(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next))ll=(true,lf) /\
 log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf /\
 In pair(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next)) /\
 heap_wf(freeze(refined_context(fst pair))) /\
 seeded_case_checks nl rho' w c origin(fst pair) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho' w values reads logical private(union_perm logical private)pair.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private loc log K final
 Model Wf State Env Vars Meaning Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w logical Meaning)as[reads Trace].
 exists reads; split; [exact Trace|]. eapply prepare_tagged_source_sound; eassumption.
Qed.
