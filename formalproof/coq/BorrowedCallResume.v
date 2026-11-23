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
From HybridQCP Require Import TaggedSourceContinuation TaggedSourceCallFrame HybridCallBoundary CallBoundary BorrowedAccessBounds ConsumeBounds WriteBounds.
From HybridQCP Require Import BorrowedHeapRestore BorrowedCallConsume.
Definition resume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log
 (Q:tagged_resources->nat->continuation) :=
 consume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log
 (fun out ll=>let restored:=restore_access_heap(retained_call_tags select tags)(call_post_boundary out)in
 Q(retained_call_tags select tags)(tagged_continuation_bound start restored)restored ll).
Lemma resume_owned_call_pre_keeps fuel canonical check table nl cert keep select tags context env pre start loc log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(resume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q)).
Proof. intros Keep; apply consume_owned_call_pre_keeps; intros out ll; apply Keep. Qed.
Theorem resume_owned_call_pre_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context before tags owned borrowed env pre start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho context before ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars env) ->below start(read_formula_vars pre) ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 resume_owned_call_pre fuel canonical check table nl cert keep select tags context env pre start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists logical remaining reads rho' next out ll lf,
 subperm logical owned /\subperm remaining owned /\disjoint logical(union_perm remaining borrowed) /\
 source_value_trace(recursive_read_predicates canonical table nl)nl rho(terms_denote rho env)before pre logical reads /\
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\heap_wf(freeze out) /\
 map snd(retained_call_tags select tags)=h(freeze out) /\
 (forall after,protected_call_effect before(union_perm remaining borrowed)after ->
 models(recursive_read_predicates canonical table nl)nl rho' out after /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho' after(retained_call_tags select tags)remaining borrowed) /\
 Q(retained_call_tags select tags)next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context before tags owned borrowed env pre start cert keep select loc log Q final
 Policy Model Wf Bound Env Vars Shape Access Keep Run Valid.
 unfold resume_owned_call_pre in Run.
 destruct(@consume_owned_call_pre_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho context before tags owned borrowed env pre start cert keep select loc log
 (fun out ll=>let restored:=restore_access_heap(retained_call_tags select tags)(call_post_boundary out)in
 Q(retained_call_tags select tags)(tagged_continuation_bound start restored)restored ll)final
 Policy Model Wf Bound Env Vars Shape Access ltac:(intros out ll; apply Keep)Run Valid)
 as(logical & remaining & reads & Inside & Included & Retained & Apart & Trace & rho' & residual & ll & lf & Agree & Sub & Residual & Wres & Empty & Private & RetainedSub & End & Vl & Vf).
 set(out:=restore_access_heap(retained_call_tags select tags)(call_post_boundary residual)).
 destruct(tagged_continuation_bounded start out)as[Le Bout].
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho' before(retained_call_tags select tags)remaining borrowed)as Retained'.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite retained_call_erasure,Shape; apply filtered_resources_bounded,bound_h,Bound|exact Agree|exact Retained]. }
 exists logical,remaining,reads,rho',(tagged_continuation_bound start out),out,ll,lf.
 split; [exact Inside|]. split; [exact Included|]. split; [exact Apart|]. split; [exact Trace|].
 split; [exact Agree|]. split; [exact Le|]. split; [exact Bout|]. split; [exact Wres|]. split; [reflexivity|]. split.
 - intros after Effect.
   assert(tagged_access_model(recursive_read_predicates canonical table nl)rho' after(retained_call_tags select tags)remaining borrowed)as AfterAccess.
   { eapply retained_access_after_call; [apply recursive_read_predicates_local,Local|exact Retained'|exact Effect]. }
   destruct(@tagged_private_after_call(recursive_read_predicates canonical table nl)nl rho' before
     (read_logical_permission logical(union_perm logical(union_perm remaining borrowed))reads)(union_perm remaining borrowed)residual after
     (@recursive_read_predicates_local canonical table nl Local)Effect Residual Empty Private)as[Boundary Rest].
   split; [eapply restore_access_heap_models; [exact Boundary|exact AfterAccess]|exact AfterAccess].
 - split; [exact End|]. split; assumption.
Qed.
