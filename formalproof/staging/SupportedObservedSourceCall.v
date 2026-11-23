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
From HybridQCP Require Import CallArguments SupportedSourceExit ConditionalEval.
From HybridQCP Require Import BorrowedArguments BorrowedFreshSourceCall.
From HybridQCP Require Import ObservedFreshCall.
From HybridQCPWork Require Import ObservedSupportedCallFrame SupportedObservedFreshCall.
Definition checked_supported_observed_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q :=
 let '(_,logs):=addcheck context loc(supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre)log in
 supported_observed_fresh_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start logs Q.
Lemma checked_supported_observed_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(checked_supported_observed_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q)).
Proof. intros Keep v Member; apply supported_observed_fresh_call_keeps; [exact Keep|right; exact Member]. Qed.
Theorem checked_supported_observed_call_precondition demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q final rho w :
 models(recursive_read_predicates canonical table nl)nl rho context w ->(forall tags next,preserves_log(Q tags next)) ->
 checked_supported_observed_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre)).
 change(supported_observed_fresh_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start(vc::log)Q=(true,final))in Run.
 pose proof(@supported_observed_fresh_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept]. exact(Valid rho w Model).
Qed.
Definition exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q :=
 eval_arguments check s es start log(fun context args next ll=>
 match get_local x(gamma(freeze context))with
 |None=>(false,ll)
 |Some destination=>checked_supported_observed_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next ll Q end).
Lemma exec_supported_observed_source_call_keeps demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q)).
Proof.
 intros Keep; apply eval_arguments_keeps_log; intros context args next ll v Member;
 destruct(get_local x(gamma(freeze context))); [apply checked_supported_observed_call_keeps; assumption|exact Member].
Qed.
Theorem exec_supported_observed_source_call_prefix demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q final rho w owned borrowed :
 symcheck_sound check ->models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho1 context args next destination ll lf,
 agrees_below start rho rho1 /\start<=next /\bounded_state next context /\below next(terms_vars args) /\below next(term_vars destination) /\
 models(recursive_read_predicates canonical table nl)nl rho1 context w /\heap_wf(freeze context) /\
 CallArguments.arguments_evaluate rho w es(terms_denote rho1 args) /\wenv w x=Some(denote rho1 destination) /\
 map snd tags=h(freeze context) /\tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed /\
 supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre rho1 w /\
 checked_supported_observed_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next ll Q=(true,lf) /\
 log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Sound Model Wf Bound Vars Shape Access Keep Run Valid.
 set(K:=fun context args next ll=>match get_local x(gamma(freeze context))with
 |None=>(false,ll)
 |Some destination=>checked_supported_observed_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros context args next ll v Member; unfold K; destruct(get_local x(gamma(freeze context))); [apply checked_supported_observed_call_keeps; assumption|exact Member]. }
 destruct(@eval_borrowed_arguments_sound es(recursive_read_predicates canonical table nl)nl rho check s w start tags owned borrowed log K final Sound Model Wf Bound Vars Shape Access KeepK Run Valid)
 as(rho1 & context & args & next & ll & lf & Agree & Le & B & Bt & M & W & Eval & Sh & Ac & Tb & End & Vl & Vf).
 unfold K in End; destruct(get_local x(gamma(freeze context)))as[destination|]eqn:Get; [|discriminate].
 exists rho1,context,args,next,destination,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact B|]. split; [exact Bt|].
 split; [eapply get_local_bounded; eauto|]. split; [exact M|]. split; [exact W|]. split; [exact Eval|].
 split; [eapply get_local_sound; [exact(proj1(proj2(proj2 M)))|exact Get]|].
 split; [exact Sh|]. split; [exact Ac|]. split; [eapply checked_supported_observed_call_precondition; eauto|]. split; [exact End|]. split; assumption.
Qed.

From HybridQCP Require Import BorrowedSourceCallSound.
From HybridQCP Require Import ObservedReadPartition.
Theorem exec_supported_observed_source_call_partial_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T start pre post cert keep select upd code impl tags owned protected log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn pre post ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho before tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists values address,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 (exists support,subperm support(wperm before) /\read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before pre support) /\
 (forall value middle,impl fn values before value middle ->exists rho' next out written out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<next /\concrete_write middle address T value written /\
 bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out written /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' written out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected written).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho s before loc fn es x T start pre post cert keep select upd code impl tags owned protected log Q final
 Policy Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape[borrowed[Access[ProtectedApart ProtectedSub]]]Keep Run Valid.
 destruct(@exec_supported_observed_source_call_prefix demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q final rho before owned borrowed
 Sound Model Wf Bound ExprVars Shape Access Keep Run Valid)
 as(rho1 & context & args & na & destination & logs & done & A1 & Le1 & B1 & Args & Dest & M1 & W1 & Eval & Address & Sh1 & Ac1 & Supported & CallRun & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1 s before)as Old.
 { apply(@snapshot_agree _ _ rho rho1(freeze s)before(bounded_agreement Bound A1)),Model. }
 exists(terms_denote rho1 args),(denote rho1 destination); split; [exact Eval|]. split; [exact Address|]. split.
 - destruct Supported as[support[Sub Meaning]]; exists support; split; [exact Sub|].
   apply(@read_source_agree pre _ _ rho rho1 _ _ _ (bounded_agreement PreVars A1)); exact Meaning.
 - intros value middle Actual.
   assert(forall logical remaining,subperm logical owned ->subperm remaining owned ->
   read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho1(terms_denote rho1 args)before pre logical ->
   tagged_access_model(recursive_read_predicates canonical table nl)rho1 before(retained_call_tags(select context args na)tags)remaining borrowed ->
   disjoint logical(union_perm remaining borrowed) ->
   protected_call_effect before(union_perm(union_perm remaining borrowed)protected)middle /\exists returned,
   read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(value::terms_denote rho1 args)middle post returned /\subperm returned(wperm middle) /\disjoint returned(union_perm(union_perm remaining borrowed)protected))as Fixed.
   { intros logical remaining Sub Rem Meaning Ret Apart.
     eapply Contract; [| | |exact Meaning|exact Actual].
     - intros a H; apply(proj2(proj2(proj2 Ac1))); left; apply Sub,H.
     - intros a[Frame|Private]; [apply(proj2(proj2(proj2 Ret))),Frame|apply ProtectedSub,Private].
     - intros a Logical[Frame|Private]; [exact(Apart a Logical Frame)|exact(ProtectedApart a(Sub a Logical)Private)]. }
   unfold checked_supported_observed_call in CallRun; cbn [addcheck] in CallRun.
   destruct(@supported_observed_fresh_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rho1 context before middle tags owned borrowed protected args destination T pre post na cert keep(select context args na)upd code s loc fn impl value _ Q done
   Policy Update Scope Old(@below_mono start na _ Le1 Bound)Args Dest Actual M1 W1 B1
   (@below_mono start na _ Le1 PreVars)(@below_mono start na _ Le1 PostVars)Sh1 Ac1 ProtectedApart ProtectedSub Fixed Keep CallRun Vf1)
   as(rho2 & next & out & written & out_tags & new_owned & ll & lf & A2 & Le2 & Write & B & M & W & Sh & Ac & Tb & End & Vl & Vf & Effect).
   exists rho2,next,out,written,out_tags,new_owned,ll,lf; split.
   + intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt).
   + split; [lia|]. split; [exact Write|]. split; [exact B|]. split; [exact M|]. split; [exact W|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; assumption.
Qed.
