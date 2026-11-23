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
From HybridQCP Require Import TaggedSourceTree TaggedSourceTreeAnalysis TaggedSourceTreeFootprints EffectAnalysis TaggedSourceConsumeScope.
From HybridQCP Require Import TaggedSourcePreparationScope.
Definition scoped_tagged_source_transfer pred nl specs selected scope_env body rho w start logical private reads Q :=exists rho' out ll lf,
 agrees_below start rho rho' /\
 subperm(read_logical_permission logical(union_perm logical private)reads)(wperm w) /\
 symbolic_models pred rho'(freeze out)(transfer w(read_logical_permission logical(union_perm logical private)reads)) /\
 heap_wf(freeze out) /\hopt(freeze out)=[] /\heap_meaning pred rho'(h(freeze out))(wmem w)private /\
 subperm private(wperm(transfer w(read_logical_permission logical(union_perm logical private)reads))) /\
 Q out ll=(true,lf) /\log_valid pred nl ll /\log_valid pred nl lf /\
 tagged_tree_scoped_heap selected pred nl specs rho' scope_env body(h(freeze out))(wmem w)private.
Theorem consume_tagged_source_scoped_from_trace fuel check actual_check table nl demand checker specs scope_check source scope_env body :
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
 below start(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho scope_env body(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 preserves_log Q ->
 consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 scoped_tagged_source_transfer(recursive_read_predicates check table nl)nl specs(select_havoc scope_check source(tagged_tree_write_hints body))scope_env body rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private reads cert keep loc log Q final
 Policy Model Wf State Env Vars Trace Private BodyVars PrivateScope SubPrivate SubSource Apart Keep Run Valid.
 destruct(@prepare_tagged_source_scoped fuel check actual_check table nl demand checker specs scope_check source scope_env body Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start logical private reads loc log
 (fun _ _ _ _ paths logs=>consume_tagged_paths(recursive_read_predicates check table nl)nl cert actual_check keep loc paths logs Q)final
 Model Wf State Env Vars Trace Private BodyVars PrivateScope SubPrivate SubSource Apart
 ltac:(intros c rs next checked paths logs; apply consume_tagged_paths_keeps,Keep)Run Valid)
 as(cases & origin & c & rs & rho' & next & checked & tags & logs & done & values & pair & Normalized & Case & Seed & Agree & Next & VL & VF & Member & PathWf & Tests & Result & Scope1).
 destruct(@run_tagged_paths_member(recursive_read_predicates check table nl)nl
 (fun path ll=>consume_prepared_tagged_path(recursive_read_predicates check table nl)nl cert actual_check keep loc path ll Q)
 _ pair logs done ltac:(intros path ll; apply consume_prepared_tagged_keeps,Keep)Member Next VF)
 as(before & after & Step & PathValid).
 assert(subperm(union_perm logical private)(wperm w))as Sub by(intros x[L|P]; [apply SubSource,L|apply SubPrivate,P]).
 destruct(@consume_prepared_tagged_path_scoped(recursive_read_predicates check table nl)nl specs scope_env body(select_havoc scope_check source(tagged_tree_write_hints body))rho' cert actual_check keep loc pair before Q after w
 values reads logical private(union_perm logical private)ActualSound Policy Result PathWf Scope1 Sub Keep Step PathValid)
 as(out & ll & lf & SubTarget & Out & OutWf & Shape & Empty & Frame & Retained & QRun & Vll & Vlf & ScopeOut).
 exists rho',out,ll,lf; split; [exact Agree|]; split; [exact SubTarget|]; split; [exact Out|]; split; [exact OutWf|].
 split; [exact Empty|]; split; [exact Frame|]; split; [exact Retained|]; split; [exact QRun|]; split; [exact Vll|]; split; assumption.
Qed.


Theorem consume_tagged_source_scoped_from_meaning fuel check actual_check table nl demand checker specs scope_check source scope_env body :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start logical private cert keep loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze context))(wmem w)private ->
 below start(tagged_tree_vars specs body) ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho scope_env body(h(freeze context))(wmem w)private ->
 subperm private(wperm w) ->subperm logical(wperm w) ->disjoint logical private ->
 preserves_log Q ->
 consume_tagged_source fuel check actual_check table nl cert keep context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists reads,source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 scoped_tagged_source_transfer(recursive_read_predicates check table nl)nl specs(select_havoc scope_check source(tagged_tree_write_hints body))scope_env body rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start logical private cert keep loc log Q final
 Policy Model Wf State Env Vars Meaning Private BodyVars PrivateScope SubPrivate SubSource Apart Keep Run Valid.
 destruct(@source_meaning_has_value_trace f(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w logical Meaning)as[reads Trace].
 exists reads; split; [exact Trace|]; eapply consume_tagged_source_scoped_from_trace; eassumption.
Qed.

Lemma scoped_tagged_source_transfer_forget pred nl specs selected scope_env body rho w start logical private reads Q :
 scoped_tagged_source_transfer pred nl specs selected scope_env body rho w start logical private reads Q ->
 tagged_source_transfer pred nl rho w start logical private reads Q.
Proof.
 intros(rho1 & out & ll & lf & Agree & Sub & Model & Wf & Empty & Heap & Retained & Run & VL & VF & Scope).
 exists rho1,out,ll,lf; split; [exact Agree|]; split; [exact Sub|]; split; [exact Model|]; split; [exact Wf|];
 split; [exact Empty|]; split; [exact Heap|]; split; [exact Retained|]; split; [exact Run|]; split; assumption.
Qed.
