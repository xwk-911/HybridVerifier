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
From HybridQCP Require Import BorrowedSourceProduction BorrowedWriteEffect.
From HybridQCP Require Import ObservedReadPartition ObservedSourceProduction.
From HybridQCP Require Import ObservedSupportedCallFrame AllocationFacts.
From HybridQCP Require Import SupportedObservedFactContractCall.
(* This local VC mentions only the declared postcondition and the actual
   resource frame. It does not mention program runs or a callee's soundness. *)
Definition observed_post_facts_goal pred nl original retained post_env post facts :valuation->world->Prop :=fun rho before=>
 forall owned seen remaining after returned,
 tagged_access_model pred rho before original owned seen ->
 tagged_access_model pred rho before retained remaining seen ->
 protected_call_effect before(union_perm remaining seen)after ->
 read_source_meaning pred nl rho(terms_denote rho post_env)after post returned ->
 subperm returned(wperm after) ->disjoint returned(union_perm remaining seen) ->
 Forall(fun P=>prop_meaning P rho)facts.
Definition certified_observed_fact_contract_call demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc log Q :=
 let '(_,checked_log):=addcheck context loc(observed_post_facts_goal(recursive_read_predicates canonical table nl)nl tags(retained_call_tags select tags)post_env post facts)log in
 resume_owned_call_pre fuel canonical check table nl cert keep select tags context pre_env pre start loc checked_log
 (fun retained next residual ll=>check_observed_call_frame(recursive_read_predicates canonical table nl)nl demand tags retained context pre_env pre loc ll
 (fun _ checked_log=>produce_observed_source fuel canonical check table nl retained (assume_facts residual facts) post_env post next loc checked_log Q)).
Lemma certified_observed_fact_contract_call_keeps demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(certified_observed_fact_contract_call demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc log Q)).
Proof.
 intros Keep v Member; apply supported_observed_fact_contract_call_keeps; [exact Keep|right; exact Member].
Qed.
Theorem certified_observed_fact_contract_call_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context before after tags owned borrowed protected pre_env pre post_env post start facts cert keep select loc log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 models(recursive_read_predicates canonical table nl)nl rho context before ->heap_wf(freeze context) ->bounded_state start context ->
 below start(flat_map prop_vars facts) ->
 below start(terms_vars pre_env) ->below start(read_formula_vars pre) ->below start(terms_vars post_env) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze context) ->tagged_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 disjoint owned protected ->subperm protected(wperm before) ->
 (forall logical remaining,subperm logical owned ->subperm remaining owned ->
 read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho(terms_denote rho pre_env)before pre logical ->
 tagged_access_model(recursive_read_predicates canonical table nl)rho before(retained_call_tags select tags)remaining borrowed ->
 disjoint logical(union_perm remaining borrowed) ->
 protected_call_effect before(union_perm(union_perm remaining borrowed)protected)after /\exists returned,
 read_source_meaning(recursive_read_predicates canonical table nl)nl rho(terms_denote rho post_env)after post returned /\
 subperm returned(wperm after) /\disjoint returned(union_perm(union_perm remaining borrowed)protected)) ->
 (forall tags next,preserves_log(Q tags next)) ->
 certified_observed_fact_contract_call demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next out out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<=next /\bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' after out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho context before after tags owned borrowed protected pre_env pre post_env post start facts cert keep select loc log Q final
 Policy Model Wf Bound FactsBound PreEnv PreVars PostEnv PostVars Shape Access ProtectedApart ProtectedSub Contract Keep Run Valid.
 set(facts_vc:=HVC loc(freeze context)(observed_post_facts_goal(recursive_read_predicates canonical table nl)nl tags(retained_call_tags select tags)post_env post facts))in *.
 change(supported_observed_fact_contract_call demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc(facts_vc::log)Q=(true,final))in Run.
 pose proof(@supported_observed_fact_contract_call_keeps demand fuel canonical check table nl cert keep select tags context pre_env pre post_env post start facts loc(facts_vc::log)Q Keep facts_vc(or_introl eq_refl))as FactMember.
 rewrite Run in FactMember; cbn in FactMember.
 assert(observed_post_facts_goal(recursive_read_predicates canonical table nl)nl tags(retained_call_tags select tags)post_env post facts rho before)as FactCertificate.
 { pose proof Valid as All; apply Forall_forall with(x:=facts_vc)in All; [exact(All rho before Model)|exact FactMember]. }
 destruct(@resume_owned_call_pre_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho context before tags owned borrowed pre_env pre start cert keep select loc(facts_vc::log)
 (fun retained next residual ll=>check_observed_call_frame(recursive_read_predicates canonical table nl)nl demand tags retained context pre_env pre loc ll
 (fun _ checked_log=>produce_observed_source fuel canonical check table nl retained (assume_facts residual facts) post_env post next loc checked_log Q))final
 Policy Model Wf Bound PreEnv PreVars Shape Access ltac:(intros retained next residual ll; apply check_observed_call_frame_keeps; intros checked checked_log; apply produce_observed_source_keeps,Keep)Run Valid)
 as(logical & remaining & reads & rho1 & next & residual & logs & done & Inside & Included & Apart & Trace & Agree1 & Le1 & B1 & W1 & S1 & Across & Produce & Vl & Vf).
 assert(protected_call_effect before(union_perm remaining borrowed)before)as Identity.
 { constructor; [unfold memory_agrees; intros; reflexivity| |reflexivity]. intros a[Own|Borrow]; apply(proj2(proj2(proj2 Access))); [left; apply Included,Own|right; exact Borrow]. }
 destruct(Across before Identity)as[Same Retained1].
 assert(tagged_access_model(recursive_read_predicates canonical table nl)rho before(retained_call_tags select tags)remaining borrowed)as Retained.
 { eapply tagged_access_agrees; [unfold access_vars; rewrite retained_call_erasure,Shape; apply filtered_resources_bounded,bound_h,Bound|
 intros x Lt; symmetry; apply Agree1,Lt|exact Retained1]. }
 pose proof(@check_observed_call_frame_certifies(recursive_read_predicates canonical table nl)nl demand tags(retained_call_tags select tags)context pre_env pre loc logs
 (fun _ checked_log=>produce_observed_source fuel canonical check table nl(retained_call_tags select tags)(assume_facts residual facts)post_env post next loc checked_log Q)done rho before
 Model ltac:(intros checked checked_log; apply produce_observed_source_keeps,Keep)Produce Vf)as FrameGoal.
 destruct(FrameGoal owned borrowed remaining Access Retained)as[support[SupportOwned[SupportApart Supported]]].
 destruct(Contract support remaining SupportOwned Included Supported Retained SupportApart)as[FullEffect[returned[Post[SubReturned FullSeparate]]]].
 unfold check_observed_call_frame in Produce; cbn[addcheck]in Produce.
 set(frame_vc:=HVC loc(freeze context)(observed_call_frame_goal(recursive_read_predicates canonical table nl)nl demand tags(retained_call_tags select tags)pre_env pre))in *.
 assert(protected_call_effect before(union_perm remaining borrowed)after)as Effect.
 { eapply protected_effect_restrict with(private:=union_perm(union_perm remaining borrowed)protected); [intros x Own; left; exact Own|exact FullEffect]. }
 assert(disjoint returned(union_perm remaining borrowed))as Separate
 by(intros x Own Old; apply(FullSeparate x Own); left; exact Old).
 assert(Forall(fun P=>prop_meaning P rho)facts)as FactsTrue.
 { eapply FactCertificate; [exact Access|exact Retained|exact Effect|exact Post|exact SubReturned|exact Separate]. }
 destruct(Across after Effect)as[AfterModel AfterAccess].
 assert(read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(terms_denote rho1 post_env)after post returned)as Post1.
 { rewrite <-(@terms_agree rho rho1 post_env(bounded_agreement PostEnv Agree1)).
   apply(@read_source_agree post(recursive_read_predicates canonical table nl)nl rho rho1(terms_denote rho post_env)after returned(bounded_agreement PostVars Agree1)); exact Post. }
 assert(Forall(fun P=>prop_meaning P rho1)facts)as Facts1.
 { apply Forall_forall; intros P Member.
   apply(proj1(@prop_stable P rho rho1 ltac:(intros x InVars; symmetry; apply Agree1,FactsBound; apply in_flat_map; exists P; auto))).
   apply Forall_forall with(x:=P)in FactsTrue; assumption. }
 pose proof(assume_facts_models AfterModel Facts1)as AddedModel.
 pose proof(assume_facts_wf residual facts W1)as AddedWf.
 pose proof(@assume_facts_bounded next residual facts B1(@below_mono start next _ Le1 FactsBound))as AddedBound.
 assert(map snd(retained_call_tags select tags)=h(freeze(assume_facts residual facts)))as AddedShape.
 { rewrite(proj1(assume_facts_heaps residual facts)); exact S1. }
 destruct(@produce_observed_source_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho1 (assume_facts residual facts) after(retained_call_tags select tags)post_env post next returned remaining borrowed loc(frame_vc::logs)Q done
 AddedModel AddedWf AddedBound(@below_mono start next _ Le1 PostEnv)(@below_mono start next _ Le1 PostVars)Post1 AddedShape AfterAccess SubReturned Separate Keep Produce Vf)
 as(post_reads & rho2 & last & out & out_tags & ll & lf & PostTrace & Agree2 & Le2 & Bout & Mout & Wout & ShapeOut & AccessOut & TagsBound & End & Vl2 & Vf2).
 exists rho2,last,out,out_tags,(union_perm returned remaining),ll,lf; split; [intros x Lt; rewrite(Agree2 x ltac:(lia)); exact(Agree1 x Lt)|].
 split; [lia|]. split; [exact Bout|]. split; [exact Mout|]. split; [exact Wout|]. split; [exact ShapeOut|]. split.
 - exists(observed_read_permission borrowed(union_perm returned(union_perm remaining borrowed))post_reads); split; [exact AccessOut|]. split.
   + intros x[New|Old]Private; [apply(FullSeparate x New); right; exact Private|exact(ProtectedApart x(Included x Old)Private)].
   + intros x Own; apply(protected_permission FullEffect); right; exact Own.
 - split; [exact TagsBound|]. split; [exact End|]. split; [exact Vl2|]. split; [exact Vf2|].
   eapply protected_effect_restrict with(private:=union_perm(union_perm remaining borrowed)protected); [intros x Own; right; exact Own|exact FullEffect].
Qed.
