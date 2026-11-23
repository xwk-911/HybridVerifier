From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourcePreparation TaggedSourceTree TaggedSourceTreeAnalysis TaggedSourceTreeFootprints TaggedSourceArgumentScope TaggedSourceProtectionAgreement EffectAnalysis.
From HybridQCP Require Import TaggedSourceSeedScope.
Theorem prepare_tagged_source_scoped fuel check actual_check table nl demand checker specs scope_check source scope_env body :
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
 below start(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho scope_env body(h(freeze context))(wmem w)private ->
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
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho' scope_env body(partition_side false(snd pair))(wmem w)private.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads loc log K final
 Model Wf State Env Vars Trace Private BodyVars PrivateScope SubPrivate SubSource Apart Keep Run Valid.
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
 assert(tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho1 scope_env body(h(freeze context))(wmem w)private)as Scope1.
 { eapply tagged_scoped_heap_valuation; [exact(bounded_agreement(bound_h State)Agree)| |exact PrivateScope].
   intros q Calls a Own; eapply tagged_tree_call_protection_agree; [exact(bounded_agreement BodyVars Agree)|apply Calls,Own]. }
 destruct(@prepare_source_cases_member(recursive_read_predicates check table nl)nl
 (fun c ll=>prepare_tagged_seeded_case fuel check actual_check table nl context c origin loc ll(K c))cases c log final
 ltac:(intros c' logs; apply prepare_tagged_seeded_case_keeps,Keep)Member Run Valid)as[before[after[CaseRun CaseValid]]].
 apply Forall_forall with(x:=c)in Bounds; [|exact Member].
 destruct(@prepare_tagged_seeded_case_scoped fuel check actual_check table nl demand checker specs scope_check source scope_env body Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 context w c origin logical private values case_reads loc before(K c)after Model1 Wf(@below_mono start origin _ Le State)Bounds
 CaseTrace CaseMeaning Private1 (@below_mono start origin _ Le BodyVars)Scope1 SubPrivate SubSource Apart(Keep c)CaseRun CaseValid)
 as(rs & rho2 & next & checked & tags & ll & lf & rho3 & pair & Seed & Agree3 & Le3 & Bound3 & Model3 & Wf3 & KRun & Vl & Vf & Path & Tests & Result & SeedHeap & Scope3).
 exists cases,origin,c,rs,rho3,next,checked,tags,ll,lf,values,pair; split; [reflexivity|]; split; [exact Member|]; split; [exact Seed|]; split.
 - intros x Lt; rewrite(Agree3 x ltac:(lia)); exact(Agree x Lt).
 - split; [exact KRun|]; split; [exact Vl|]; split; [exact Vf|]; split; [exact Path|]; split; [eapply tagged_prepared_path_wf; eassumption|]; split; [exact Tests|]; split; [|exact Scope3].
   eapply tagged_path_same_reads; [intro x; symmetry; apply Same|exact Result].
Qed.

