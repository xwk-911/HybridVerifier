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
Definition regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q :=
 supported_observed_source_fact_return_call demand fuel canonical check table nl cert keep select upd code old tags context
 (fresh_call_event loc fn args destination T start) args pre (Sym start::args) post (S start)(regional_allocation_facts allocation context regions(Sym start)) log Q.
Lemma regional_observed_allocator_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q)).
Proof. apply supported_observed_source_fact_return_call_keeps. Qed.
Theorem regional_observed_allocator_call_sound fuel canonical check table nl demand checker :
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
 below start(allocation_region_vars regions) ->Forall(region_certified rho before)regions ->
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
 regional_observed_allocator_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out written out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<next /\
 concrete_write middle(denote rho destination)T value written /\bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out written /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' written out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected written.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context before middle tags owned borrowed protected args destination T pre post start allocation regions cert keep select upd code old loc fn impl value log Q final
 Policy Update Scope Old OldBound Args Destination Actual Allocator Model Wf Bound RegionVars RegionCert PreVars PostVars Shape Access ProtectedApart ProtectedSub Contract Keep Run Valid.
 set(rho1:=assign_symbol rho start value).
 assert(agrees_below start rho rho1)as A1 by apply fresh_return_agrees.
 assert(models(recursive_read_predicates canonical table nl)nl rho1 old before)as Old1.
 { apply(@snapshot_agree _ _ rho rho1(freeze old)before(bounded_agreement OldBound A1)); exact Old. }
 assert(models(recursive_read_predicates canonical table nl)nl rho1 context before)as Model1.
 { apply(@snapshot_agree _ _ rho rho1(freeze context)before(bounded_agreement Bound A1)); exact Model. }
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho1 before tags owned borrowed)as Access1.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite Shape; apply bound_h,Bound|exact A1|exact Access]. }
 assert(terms_denote rho1 args=terms_denote rho args)as Args1.
 { symmetry; apply terms_agree; exact(bounded_agreement Args A1). }
 assert(denote rho1(Sym start)=value)as Value1 by apply fresh_return_value.
 assert(interpreted_call impl rho1(fresh_call_event loc fn args destination T start)before middle)as Actual1.
 { unfold interpreted_call; cbn [fresh_call_event call_function call_arguments call_result]; rewrite Args1,Value1; exact Actual. }
 assert(below(S start)(terms_vars(Sym start::args)))as PostEnv.
 { cbn; intros x[<-|H]; [lia|specialize(Args x H); lia]. }
 assert(Forall(fun P=>prop_meaning P rho1)(regional_allocation_facts allocation context regions(Sym start)))as Facts1.
 { eapply regional_allocation_facts_true.
   - destruct Model1 as[H[O[G[P N]]]]; exact(conj H(conj O(conj G P))).
   - eapply allocation_regions_agree; [exact(bounded_agreement RegionVars A1)|exact RegionCert].
   - rewrite Value1; exact Allocator. }
 assert(below(S start)(flat_map prop_vars(regional_allocation_facts allocation context regions(Sym start))))as FactsBound.
 { eapply regional_allocation_facts_bounded.
   - exact(@below_mono start(S start)_(Nat.le_succ_diag_r start)Bound).
   - cbn; intros x[<-|[]]; lia.
   - exact(@below_mono start(S start)_(Nat.le_succ_diag_r start)RegionVars). }
 pose proof(@supported_observed_source_fact_return_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1 context before middle tags owned borrowed protected args pre(Sym start::args)post(S start)(regional_allocation_facts allocation context regions(Sym start))cert keep select upd code old(fresh_call_event loc fn args destination T start)impl log Q final
 Policy Update Scope Old1
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)OldBound)
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)Args)
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)Destination)
 ltac:(cbn; intros x[<-|[]]; lia)Actual1 Model1 Wf
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)Bound) FactsBound Facts1
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)Args)
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)PreVars)PostEnv
 (@below_mono start(S start)_ (Nat.le_succ_diag_r start)PostVars)Shape Access1 ProtectedApart ProtectedSub)as Result.
 assert(forall logical remaining,subperm logical owned ->subperm remaining owned ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho1(terms_denote rho1 args)before pre logical ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho1 before(retained_call_tags select tags)remaining borrowed ->
 disjoint logical(union_perm remaining borrowed) ->
 protected_call_effect before(union_perm(union_perm remaining borrowed)protected)middle /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1(Sym start::args))middle post returned /\
 subperm returned(wperm middle) /\disjoint returned(union_perm(union_perm remaining borrowed)protected))as Contract1.
 { intros logical remaining Sub Rem Pre Ret Apart.
   assert(read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho args)before pre logical)as Pre0.
   { rewrite Args1 in Pre; apply(@read_source_agree pre _ _ rho rho1 _ _ _ (bounded_agreement PreVars A1)); exact Pre. }
   assert(tagged_access_model(recursive_read_predicates canonical table nl)rho before(retained_call_tags select tags)remaining borrowed)as Ret0.
   { eapply tagged_access_agrees; [unfold access_vars; rewrite retained_call_erasure,Shape; apply filtered_resources_bounded,bound_h,Bound|intros x Lt; symmetry; apply A1,Lt|exact Ret]. }
   destruct(Contract logical remaining Sub Rem Pre0 Ret0 Apart)as[Effect[returned[Post[Included Separate]]]].
   split; [exact Effect|]. exists returned; split; [|tauto].
   change(read_source_meaning (recursive_read_predicates canonical table nl) nl rho1(denote rho1(Sym start)::terms_denote rho1 args)middle post returned).
   rewrite Args1,Value1; apply(@read_source_agree post _ _ rho rho1 _ _ _ (bounded_agreement PostVars A1)); exact Post. }
 destruct(Result Contract1 Keep Run Valid)as(rho2 & next & out & written & out_tags & new_owned & ll & lf & A2 & Le & Write & B & M & W & Sh & Ac & Tb & End & Vl & Vf & Effect).
 cbn [fresh_call_event call_destination call_destination_type call_result]in Write.
 rewrite Value1,(@term_below_agree start rho rho1 destination Destination A1)in Write.
 exists rho2,next,out,written,out_tags,new_owned,ll,lf; split.
 - intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt).
 - split; [lia|]. split; [exact Write|]. split; [exact B|]. split; [exact M|]. split; [exact W|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; assumption.
Qed.
