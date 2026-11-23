From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import TaggedSourceConsume PartitionedTaggedSource BorrowedAccessWrite.
From HybridQCP Require Import BorrowedCallPartition BorrowedCallPrecheck.
Theorem consume_owned_call_pre_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w tags owned borrowed env pre start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars pre) ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 preserves_log Q ->consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists logical remaining reads,
 subperm logical owned /\subperm remaining owned /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho w(retained_call_tags select tags)remaining borrowed /\
 disjoint logical(union_perm remaining borrowed) /\
 source_value_trace(recursive_read_predicates canonical table nl)nl rho(terms_denote rho env)w pre logical reads /\
 tagged_source_transfer(recursive_read_predicates canonical table nl)nl rho w start logical(union_perm remaining borrowed)reads Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context w tags owned borrowed env pre start cert keep select loc log Q final
 Policy Model Wf Bound Env Vars Shape Access Keep Run Valid.
 destruct(@owned_call_pre_fixed_partition fuel canonical check table nl cert keep select tags context env pre start loc log Q final rho w owned borrowed
 Model Shape Access Keep Run Valid)as(logical & remaining & reads & Inside & Included & Retained & Heap & Apart & Trace).
 exists logical,remaining,reads; split; [exact Inside|]. split; [exact Included|]. split; [exact Retained|].
 split; [exact Apart|]. split; [exact Trace|].
 unfold consume_owned_call_pre in Run; destruct(retains_borrowed select tags); [|discriminate].
 eapply consume_tagged_source_from_trace;
 [exact Checker|exact Canonical|exact Sound|exact Local|exact Demand|exact Accepted|exact Coverage|exact Policy|
 apply selected_private_context_model,Model|apply selected_private_context_wf,Wf|apply selected_private_context_bounded,Bound|
 exact Env|exact Vars|exact Trace|exact Heap| | |exact Apart|exact Keep|exact Run|exact Valid].
 - exact(proj2(proj2(proj2 Retained))).
 - intros a Own; apply(proj2(proj2(proj2 Access))); left; apply Inside,Own.
Qed.
