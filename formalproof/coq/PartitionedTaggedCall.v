From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadSourceCases AutomaticReadSourceCases
 ReadCaseArguments ReadSeedParameters SeededReadCaseExpansion ReadPredicateDeclarations RecursiveReadPredicates PredicateFormulaLocality
 NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage RefiningLoad RefiningArguments
 ExpressionReadFootprint ArgumentReadFootprint ReadAddressExposure SourceValueReadTrace ReadCaseValueTrace AutomaticSourceReadTrace GuardedResourceViews
 RefiningContextNL RecursiveSourcePreparation TaggedHeapPartition TaggedHeapRefinement TaggedReadPartition TaggedRecursiveArguments TaggedSeededPreparation TaggedSourcePreparation PredicatePrecision ProduceCPS TaggedMixedConsume TaggedPreparedConsume TaggedSourceConsume MixedMatching AutomaticSeededSource SourceFootprintReflection.
From HybridQCP Require Import ReadSourceInstantiation ReadInstantiationProperties ReadInstantiationCompilation CertifiedTaggedSourceConsume CertifiedTaggedSourceExit.
From HybridQCP Require Import TaggedSourceInstantiation.
From HybridQCP Require Import TaggedSourceContinuation MemoryFrame CallBoundary HybridCallBoundary CallBounds.
From HybridQCP Require Import PartitionedTaggedSource TaggedSourceCallFrame TaggedSourceInstantiation ReadInstantiationCompilation.
Import ListNotations.
Set Implicit Arguments.
Definition consume_partitioned_call_pre fuel check actual_check table nl cert keep select context args f start loc log Q :=
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context args f start loc log
 (fun out ll=>Q(tagged_continuation_bound start out)(call_post_boundary out)ll).
Lemma consume_partitioned_call_pre_keeps fuel check actual_check table nl cert keep select context args f start loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->In v(snd(consume_partitioned_call_pre fuel check actual_check table nl cert keep select context args f start loc log Q)).
Proof. intros Keep v Member; apply consume_partitioned_tagged_source_keeps; [intros out ll; apply Keep|exact Member]. Qed.
Theorem partitioned_source_instantiation fuel check actual_check table nl cert keep select context args f body start loc log Q :
 instantiate_read_source args f=Some body ->
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context [] body start loc log Q=
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context args f start loc log Q.
Proof.
 intro I; unfold consume_partitioned_tagged_source.
 rewrite(@compile_instantiated_source check(selected_private_context select context)args f body start I).
 apply consume_tagged_source_instantiation,I.
Qed.
Theorem partitioned_call_pre_instantiation fuel check actual_check table nl cert keep select context args f body start loc log Q :
 instantiate_read_source args f=Some body ->
 consume_partitioned_call_pre fuel check actual_check table nl cert keep select context [] body start loc log Q=
 consume_partitioned_call_pre fuel check actual_check table nl cert keep select context args f start loc log Q.
Proof. intro I; unfold consume_partitioned_call_pre; apply partitioned_source_instantiation,I. Qed.
Theorem consume_partitioned_call_pre_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 (forall next,preserves_log(Q next)) ->
 consume_partitioned_call_pre fuel check actual_check table nl cert keep select context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check(selected_private_context select context) env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze(selected_private_context select context)))(wmem w)private /\disjoint logical private /\
 resuming_tagged_call_frame(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep select loc log Q final
 Policy Model Wf State Env Vars Keep Run Valid.
 destruct(@consume_partitioned_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context w env f start cert keep select loc log(fun out ll=>Q(tagged_continuation_bound start out)(call_post_boundary out)ll)final
 Policy Model Wf State Env Vars ltac:(intros out ll; apply Keep)Run Valid)
 as(owned & logical & private & reads & Formula & Sub & Trace & Meaning & Private & Apart & Transfer).
 exists owned,logical,private,reads; split; [exact Formula|]; split; [exact Sub|]; split; [exact Trace|]; split; [exact Meaning|];
 split; [exact Private|]; split; [exact Apart|].
 apply resuming_tagged_source_call_frame; [apply recursive_read_predicates_local,Local|].
 apply tagged_source_transfer_resumes,Transfer.
Qed.
Lemma selected_private_is_protected pred rho before select context private protected :
 private_resources pred rho before select protected ->
 heap_meaning pred rho(h(freeze(selected_private_context select context)))(wmem before)private ->
 subperm private protected.
Proof. intros Policy Heap; exact(@filtered_heap_is_private(h(freeze context))pred rho before select protected private Policy Heap). Qed.
Lemma protected_effect_restrict before protected private after :
 subperm private protected ->protected_call_effect before protected after ->protected_call_effect before private after.
Proof.
 intros Included Effect; constructor.
 - intros a Own; apply(protected_memory Effect),Included,Own.
 - intros a Own; apply(protected_permission Effect),Included,Own.
 - exact(protected_environment Effect).
Qed.
