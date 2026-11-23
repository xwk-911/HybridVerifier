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
From HybridQCP Require Import BorrowedContractCall BorrowedPreparedReturnWrite BorrowedWriteEffect.
From HybridQCP Require Import ObservedReadPartition ObservedContractCall ObservedReturnWrite.
From HybridQCPWork Require Import SupportedObservedFactContractCall.
From HybridQCP Require Import AllocationFacts.
Definition supported_observed_source_fact_return_call demand fuel canonical check table nl cert keep select upd code old tags context event pre_env pre post_env post start facts log Q :=
 supported_observed_fact_contract_call demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts(call_location event)log
 (fun out_tags next returned ll=>return_prepared_owned_slot fuel(recursive_read_predicates canonical table nl)check table upd code old out_tags returned event next ll Q).
Lemma supported_observed_source_fact_return_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context event pre_env pre post_env post start facts log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(supported_observed_source_fact_return_call demand fuel canonical check table nl cert keep select upd code old tags context event pre_env pre post_env post start facts log Q)).
Proof. intros Keep; apply supported_observed_fact_contract_call_keeps; intros out_tags next returned ll; apply return_prepared_owned_slot_keeps,Keep. Qed.
Theorem supported_observed_source_fact_return_call_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context before middle tags owned borrowed protected pre_env pre post_env post start facts cert keep select upd code old event impl log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho old before ->bounded_state start old ->
 below start(terms_vars(call_arguments event)) ->below start(term_vars(call_destination event)) ->below start(term_vars(call_result event)) ->
 interpreted_call impl rho event before middle ->
 models(recursive_read_predicates canonical table nl)nl rho context before ->heap_wf(freeze context) ->bounded_state start context ->
 below start(flat_map prop_vars facts) ->Forall(fun P=>prop_meaning P rho)facts ->
 below start(terms_vars pre_env) ->below start(read_formula_vars pre) ->below start(terms_vars post_env) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 disjoint owned protected ->subperm protected(wperm before) ->
 (forall logical remaining,subperm logical owned ->subperm remaining owned ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho pre_env)before pre logical ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho before(retained_call_tags select tags)remaining borrowed ->
 disjoint logical(union_perm remaining borrowed) ->
 protected_call_effect before(union_perm(union_perm remaining borrowed)protected)middle /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho post_env)middle post returned /\
 subperm returned(wperm middle) /\disjoint returned(union_perm(union_perm remaining borrowed)protected)) ->
 (forall tags next,preserves_log(Q tags next)) ->
 supported_observed_source_fact_return_call demand fuel canonical check table nl cert keep select upd code old tags context event pre_env pre post_env post start facts log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out written out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<=next /\
 concrete_write middle(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))written /\bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out written /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' written out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected written.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context before middle tags owned borrowed protected pre_env pre post_env post start facts cert keep select upd code old event impl log Q final
 Policy Update Scope Old OldBound Args Destination Value Actual Model Wf Bound FactsBound FactsTrue PreEnv PreVars PostEnv PostVars Shape Access ProtectedApart ProtectedSub Contract Keep Run Valid.
 destruct(@supported_observed_fact_contract_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho context before middle tags owned borrowed protected pre_env pre post_env post start facts cert keep select(call_location event)log
 (fun out_tags next returned ll=>return_prepared_owned_slot fuel(recursive_read_predicates canonical table nl)check table upd code old out_tags returned event next ll Q)final
 Policy Model Wf Bound FactsBound FactsTrue PreEnv PreVars PostEnv PostVars Shape Access ProtectedApart ProtectedSub Contract
 ltac:(intros out_tags next returned ll; apply return_prepared_owned_slot_keeps,Keep)Run Valid)
 as(rho1 & next & returned & returned_tags & new_owned & logs & done & A1 & L1 & B1 & M1 & W1 & Shape1 & Access1 & Tags1 & Step & Vl & Vf & Effect1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1 old before)as Old1.
 { apply(@snapshot_agree _ _ rho rho1(freeze old)before(bounded_agreement OldBound A1)); exact Old. }
 assert(interpreted_call impl rho1 event before middle)as Actual1.
 { unfold interpreted_call in *; rewrite <-(@terms_agree rho rho1(call_arguments event)(bounded_agreement Args A1)),
   (@term_below_agree start rho rho1(call_result event)Value A1); exact Actual. }
 destruct(@return_observed_prepared_slot_sound fuel canonical check table nl demand checker upd code Checker Canonical Sound Local Demand Accepted Coverage
 rho1 old returned before middle impl next new_owned protected returned_tags event logs Q done Update Scope Old1 M1 Actual1 W1
 (@below_mono start next _ L1 OldBound)B1(@below_mono start next _ L1 Args)(@below_mono start next _ L1 Destination)(@below_mono start next _ L1 Value)
 Shape1 Access1 Keep Step Vf)
 as(rho2 & last & out & written & out_tags & ll & lf & A2 & L2 & Write & M2 & W2 & B2 & Shape2 & Access2 & Tags2 & End & Vl2 & Vf2 & Effect2).
 rewrite(@term_below_agree start rho rho1(call_destination event)Destination A1),(@term_below_agree start rho rho1(call_result event)Value A1)in Write.
 exists rho2,last,out,written,out_tags,new_owned,ll,lf; split; [intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt)|].
 split; [lia|]. split; [exact Write|]. split; [exact B2|]. split; [exact M2|]. split; [exact W2|]. split; [exact Shape2|].
 split; [exact Access2|]. split; [exact Tags2|]. split; [exact End|]. split; [exact Vl2|]. split; [exact Vf2|]. eapply protected_effect_compose; eassumption.
Qed.
