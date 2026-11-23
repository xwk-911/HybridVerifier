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
From HybridQCP Require Import TaggedSourceTreeFootprints TaggedSourceTreeAnalysis.
Theorem consume_prepared_tagged_path_scoped pred nl specs scope_env body selected rho cert check keep loc pair log Q final w values reads logical private total :
 symcheck_sound check ->policy_sound pred cert ->
 tagged_argument_path_model pred nl rho w values reads logical private total pair ->heap_wf(freeze(refined_context(fst pair))) ->
 tagged_tree_scoped_heap selected pred nl specs rho scope_env body(partition_side false(snd pair))(wmem w)private ->
 subperm total(wperm w) ->preserves_log Q ->
 consume_prepared_tagged_path pred nl cert check keep loc pair log Q=(true,final) ->log_valid pred nl final ->
 exists out ll lf,subperm(read_logical_permission logical total reads)(wperm w) /\
 symbolic_models pred rho(freeze out)(transfer w(read_logical_permission logical total reads)) /\heap_wf(freeze out) /\
 h(freeze out)=partition_side false(snd pair) /\hopt(freeze out)=[] /\
 heap_meaning pred rho(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical total reads))) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
 tagged_tree_scoped_heap selected pred nl specs rho scope_env body(h(freeze out))(wmem w)private.
Proof.
 intros Sound Policy Result Wf Scope Sub Keep Run Valid.
 destruct(@consume_prepared_tagged_path_sound pred nl rho cert check keep loc pair log Q final w values reads logical private total
 Sound Policy Result Wf Sub Keep Run Valid)
 as(out & ll & lf & Taken & Model & Wout & Shape & Empty & Private & Retained & End & VL & VF).
 exists out,ll,lf; split; [exact Taken|]; split; [exact Model|]; split; [exact Wout|]; split; [exact Shape|]; split; [exact Empty|];
 split; [exact Private|]; split; [exact Retained|]; split; [exact End|]; split; [exact VL|]; split; [exact VF|].
 rewrite Shape; exact Scope.
Qed.
Theorem consume_tagged_source_with_origin fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private reads cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 preserves_log Q ->
 consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists cases origin c rs rho1 next checked tags values pair out ll lf,
 automatic_read_source_cases env f start=Some(cases,origin) /\In c cases /\prepare_read_seed c origin=Some rs /\
 agrees_below start rho rho1 /\
 In pair(tagged_argument_paths tags(expand_refining_arguments actual_check checked[](read_case_arguments c)next)) /\
 tagged_argument_path_model(recursive_read_predicates check table nl)nl rho1 w values reads logical private(union_perm logical private)pair /\
 h(freeze out)=partition_side false(snd pair) /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm w) /\
 symbolic_models(recursive_read_predicates check table nl)rho1(freeze out)(transfer w(read_logical_permission logical(union_perm logical private)reads)) /\
 heap_wf(freeze out) /\hopt(freeze out)=[] /\
 heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical(union_perm logical private)reads))) /\
 Q out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads cert keep loc log Q final
 Policy Model Wf State Env Vars Trace Private SubPrivate SubSource Apart Keep Run Valid.
 destruct(@prepare_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log
 (fun _ _ _ _ paths logs=>consume_tagged_paths(recursive_read_predicates check table nl)nl cert actual_check keep loc paths logs Q)final
 Model Wf State Env Vars Trace Private SubPrivate SubSource Apart
 ltac:(intros c rs next checked paths logs; apply consume_tagged_paths_keeps,Keep)Run Valid)
 as(cases & origin & c & rs & rho' & next & checked & tags & logs & done & values & pair & Normalized & Case & Seed & Agree & Next & VL & VF & Member & PathWf & Tests & Result).
 destruct(@run_tagged_paths_member(recursive_read_predicates check table nl)nl
 (fun path ll=>consume_prepared_tagged_path(recursive_read_predicates check table nl)nl cert actual_check keep loc path ll Q)
 _ pair logs done ltac:(intros path ll; apply consume_prepared_tagged_keeps,Keep)Member Next VF)
 as(before & after & Step & PathValid).
 assert(subperm(union_perm logical private)(wperm w))as Sub by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 destruct(@consume_prepared_tagged_path_sound(recursive_read_predicates check table nl)nl rho' cert actual_check keep loc pair before Q after w
 values reads logical private(union_perm logical private)ActualSound Policy Result PathWf Sub Keep Step PathValid)
 as(out & ll & lf & SubTarget & Out & OutWf & Shape & Empty & Frame & Retained & QRun & Vll & Vlf).
 exists cases,origin,c,rs,rho',next,checked,tags,values,pair,out,ll,lf.
 split; [exact Normalized|]; split; [exact Case|]; split; [exact Seed|]; split; [exact Agree|];
 split; [exact Member|]; split; [exact Result|]; split; [exact Shape|]; split; [exact SubTarget|]; split; [exact Out|]; split; [exact OutWf|].
 split; [exact Empty|]; split; [exact Frame|]; split; [exact Retained|]; split; [exact QRun|]; split; assumption.
Qed.

