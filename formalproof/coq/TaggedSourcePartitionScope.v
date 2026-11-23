From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ResourceFilter ResourceProduction ProductionBounds ConsumeBounds WriteBounds.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedTaggedSource TaggedSourceTree TaggedSourceTreeAnalysis TaggedSourceTreeFootprints EffectAnalysis.
From HybridQCP Require Import TaggedSourceScopedTransfer.
Theorem consume_partitioned_tagged_source_scoped fuel check actual_check table nl demand checker specs scope_check source scope_env body :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 below start(tagged_tree_vars specs body) ->
 (forall private,heap_meaning(recursive_read_predicates check table nl)rho(h(freeze(selected_private_context select context)))(wmem w)private ->
 tagged_tree_scoped_heap(select_havoc scope_check source(tagged_tree_write_hints body))(recursive_read_predicates check table nl)nl specs rho scope_env body(h(freeze(selected_private_context select context)))(wmem w)private) ->
 preserves_log Q ->
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check(selected_private_context select context) env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze(selected_private_context select context)))(wmem w)private /\disjoint logical private /\
 scoped_tagged_source_transfer(recursive_read_predicates check table nl)nl specs(select_havoc scope_check source(tagged_tree_write_hints body))scope_env body rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep select loc log Q final
 Policy Model Wf State Env Vars BodyVars Scope Keep Run Valid.
 destruct(@partitioned_tagged_source_evidence fuel check actual_check table nl cert keep select context env f start loc log Q final rho w
 Model Keep Run Valid)as[owned[Sub Formula]].
 pose proof(@selected_private_context_model _ _ _ select _ _ Model)as PrivateModel.
 pose proof(@selected_private_context_bounded select context start State)as PrivateBound.
 pose proof(@selected_private_context_wf select context Wf)as PrivateWf.
 destruct(@compiled_seeded_source_exact_footprint(recursive_read_predicates check table nl)nl rho check(selected_private_context select context)w env f start owned
 Sound PrivateModel PrivateBound Env Vars Formula Sub)as(logical & private & reads & Trace & Private & Apart & Foot).
 assert(subperm logical(wperm w))as SubLogical by(intros x Own; apply Sub,Foot; auto).
 assert(subperm private(wperm w))as SubPrivate by(intros x Own; apply Sub,Foot; auto).
 exists owned,logical,private,reads; split; [exact Formula|]; split; [exact Sub|]; split; [exact Trace|]; split.
 - eapply source_value_trace_erases; exact Trace.
 - split; [exact Private|]; split; [exact Apart|].
   eapply consume_tagged_source_scoped_from_trace; [exact Checker|exact Sound|exact ActualSound|exact Local|exact Demand|exact Accepted|exact Coverage|
   exact Policy|exact PrivateModel|exact PrivateWf|exact PrivateBound|exact Env|exact Vars|exact Trace|exact Private|exact BodyVars|apply Scope,Private|exact SubPrivate|exact SubLogical|exact Apart|exact Keep|exact Run|exact Valid].
Qed.
