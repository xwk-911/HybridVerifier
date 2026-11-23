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
Definition selected_private_context select context :=
 with_heaps context(filter select(h(freeze context)))(hopt(freeze context)).
Lemma selected_private_context_model pred nl rho select context w :
 models pred nl rho context w ->models pred nl rho(selected_private_context select context)w.
Proof.
 intros[[p[Sub Heap]]Rest]; split; [|exact Rest].
 destruct(@filter_heap_subperm pred rho select(h(freeze context))(wmem w)p Heap)as[q[Included Private]].
 exists q; split; [intros x Own; apply Sub,Included,Own|exact Private].
Qed.
Lemma selected_private_context_wf select context :heap_wf(freeze context) ->heap_wf(freeze(selected_private_context select context)).
Proof. intro Wf; exact Wf. Qed.
Lemma selected_private_context_bounded select context start :bounded_state start context ->bounded_state start(selected_private_context select context).
Proof.
 intro Bound; apply with_heaps_bounded; [exact Bound|apply filtered_resources_bounded,bound_h,Bound|apply bound_hopt,Bound].
Qed.
Definition partitioned_source_certificate pred nl check select context env f start loc :=
 HVC loc(freeze context)(mixed_goal pred nl(compile_seeded_source check(selected_private_context select context)env f start)).
Definition consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context env f start loc log Q :=
 let '(_,logs):=addcheck context loc(mixed_goal(recursive_read_predicates check table nl)nl
   (compile_seeded_source check(selected_private_context select context)env f start))log in
 consume_tagged_source fuel check actual_check table nl cert keep(selected_private_context select context)env f start loc logs Q.
Lemma consume_partitioned_tagged_source_keeps fuel check actual_check table nl cert keep select context env f start loc log Q :
 preserves_log Q ->forall v,In v log ->In v(snd(consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context env f start loc log Q)).
Proof. intros Keep v Member; apply consume_tagged_source_keeps; [exact Keep|right; exact Member]. Qed.
Theorem partitioned_tagged_source_evidence fuel check actual_check table nl cert keep select context env f start loc log Q final rho w :
 models(recursive_read_predicates check table nl)nl rho context w ->preserves_log Q ->
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned,subperm owned(wperm w) /\
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check(selected_private_context select context)env f start)owned.
Proof.
 intros Model Keep Run Valid.
 set(vc:=partitioned_source_certificate(recursive_read_predicates check table nl)nl check select context env f start loc).
 change(consume_tagged_source fuel check actual_check table nl cert keep(selected_private_context select context)env f start loc(vc::log)Q=(true,final))in Run.
 pose proof(@consume_tagged_source_keeps fuel check actual_check table nl cert keep(selected_private_context select context)env f start loc(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [exact(Valid rho w Model)|exact Kept].
Qed.
Theorem consume_partitioned_tagged_source_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context w env f start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 models(recursive_read_predicates check table nl)nl rho context w ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars f) ->
 preserves_log Q ->
 consume_partitioned_tagged_source fuel check actual_check table nl cert keep select context env f start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists owned logical private reads,
 mixed_meaning(recursive_read_predicates check table nl)nl rho[]w(compile_seeded_source check(selected_private_context select context) env f start)owned /\subperm owned(wperm w) /\
 source_value_trace(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical reads /\
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)env)w f logical /\
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze(selected_private_context select context)))(wmem w)private /\disjoint logical private /\
 tagged_source_transfer(recursive_read_predicates check table nl)nl rho w start logical private reads Q.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context w env f start cert keep select loc log Q final
 Policy Model Wf State Env Vars Keep Run Valid.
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
   eapply consume_tagged_source_from_trace; [exact Checker|exact Sound|exact ActualSound|exact Local|exact Demand|exact Accepted|exact Coverage|
   exact Policy|exact PrivateModel|exact PrivateWf|exact PrivateBound|exact Env|exact Vars|exact Trace|exact Private|exact SubPrivate|exact SubLogical|exact Apart|exact Keep|exact Run|exact Valid].
Qed.
