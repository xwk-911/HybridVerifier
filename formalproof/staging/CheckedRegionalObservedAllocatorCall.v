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
From HybridQCP Require Import BorrowedCallPartition BorrowedCallResume MemoryFrame WriteBounds HybridCallBoundary PartitionedTaggedSource.
From HybridQCP Require Import BorrowedSourceProduction.
From HybridQCP Require Import ReturnCall TemplateCall CallBounds Expressions.
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite.
From HybridQCP Require Import FreshCall.
From HybridQCP Require Import BorrowedSourceReturnCall.
From HybridQCP Require Import ObservedReadPartition ObservedSourceReturnCall.
From HybridQCPWork Require Import SupportedObservedFactReturnCall CertifiedAllocationRegions.
From HybridQCP Require Import SupportedObservedReturnCall ObjectAllocation AllocationFacts FiniteMixedCalls.
From HybridQCPWork Require Import RegionalObservedAllocatorCall SupportedObservedAllocatorCall.
From HybridQCP Require Import SupportedObservedFreshCall.
Definition checked_regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q :=
 match allocation with
 |None=>supported_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start None log Q
 |Some types=>check_live_regions regions context loc log
 (fun _ checked_log=>regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start(Some types)regions checked_log Q)end.
Lemma checked_regional_observed_allocator_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(checked_regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q)).
Proof.
 intros Keep; destruct allocation as[types|]; cbn[checked_regional_observed_allocator_call].
 - apply check_live_regions_keeps; intros checked checked_log; apply regional_observed_allocator_call_keeps,Keep.
 - apply supported_observed_allocator_call_keeps,Keep.
Qed.
Theorem checked_regional_observed_allocator_call_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context before middle tags owned borrowed protected args destination T pre post start allocation regions cert keep select upd code old loc fn impl value log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho old before ->bounded_state start old ->
 below start(terms_vars args) ->below start(term_vars destination) ->
 impl fn (terms_denote rho args) before value middle ->allocator_effect allocation before value middle ->
 models(recursive_read_predicates canonical table nl)nl rho context before ->heap_wf(freeze context) ->bounded_state start context ->
 below start(allocation_region_vars regions) ->
 below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 disjoint owned protected ->subperm protected(wperm before) ->
 (forall logical remaining,subperm logical owned ->subperm remaining owned ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before pre logical ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho before(retained_call_tags select tags)remaining borrowed ->
 disjoint logical(union_perm remaining borrowed) ->
 protected_call_effect before(union_perm(union_perm remaining borrowed)protected)middle /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(value::terms_denote rho args)middle post returned /\
 subperm returned(wperm middle) /\disjoint returned(union_perm(union_perm remaining borrowed)protected)) ->
 (forall tags next,preserves_log(Q tags next)) ->
 checked_regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out written out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<next /\
 concrete_write middle(denote rho destination)T value written /\bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out written /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' written out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected written.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context before middle tags owned borrowed protected args destination T pre post start allocation regions cert keep select upd code old loc fn impl value log Q final
 Policy Update Scope Old OldBound Args Destination Actual Allocator Model Wf Bound RegionVars PreVars PostVars Shape Access ProtectedApart ProtectedSub Contract Keep Run Valid.
 destruct allocation as[types|].
 -
 assert(Forall(region_certified rho before)regions)as RegionCert.
 { eapply(@check_live_regions_certifies(recursive_read_predicates canonical table nl)nl regions context loc log
 (fun _ checked_log=>regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start(Some types)regions checked_log Q)final rho before);
 [exact Model| |exact Run|exact Valid].
   intros checked checked_log; apply regional_observed_allocator_call_keeps,Keep. }
 unfold checked_regional_observed_allocator_call,check_live_regions in Run; cbn[addcheck]in Run.
 eapply(@regional_observed_allocator_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho context before middle tags owned borrowed protected args destination T pre post start(Some types)regions cert keep select upd code old loc fn impl value
 (HVC loc(freeze context)(live_regions_goal regions)::log)Q final);
 eassumption.
 - eapply(@supported_observed_allocator_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho context before middle tags owned borrowed protected args destination T pre post start None cert keep select upd code old loc fn impl value log Q final); eassumption.
Qed.
Lemma checked_regional_observed_nonallocator demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start regions log Q :
 checked_regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start None regions log Q=
 supported_observed_fresh_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q.
Proof. reflexivity. Qed.
