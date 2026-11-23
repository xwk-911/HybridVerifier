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
From HybridQCP Require Import ObservedSupportedCallFrame SupportedObservedFreshCall.
From HybridQCP Require Import ProgramExec ObservedProgramFrameSound SupportedObservedSourceCall BorrowedSourceCallSound ObservedReadPartition.
From HybridQCP Require Import ObservedContractValuation FiniteMixedCalls.
From HybridQCP Require Import AllocatorObservedSourceCall CheckedRegionalObservedAllocatorCall CertifiedAllocationRegions.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall CertifiedAllocationSourceCall.
Theorem exec_certified_allocation_source_call_at_sound fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T start pre post allocation regions primitive cert keep select upd code impl tags owned protected log Q final,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall values initial value returned,primitive=true ->impl fn values initial value returned ->allocator_effect allocation initial value returned) ->
 (forall context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions context args next))) ->
 observed_contract_at(recursive_read_predicates canonical table nl)nl demand impl rho fn pre post ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho before tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists values address,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 (exists support,subperm support(wperm before) /\read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho values before pre support) /\
 (forall value middle,impl fn values before value middle ->exists rho' next out written out_tags new_owned ll lf,
 agrees_below start rho rho' /\start<next /\concrete_write middle address T value written /\
 bounded_state next out /\models(recursive_read_predicates canonical table nl)nl rho' out written /\heap_wf(freeze out) /\
 map snd out_tags=h(freeze out) /\observed_access_model(recursive_read_predicates canonical table nl)rho' written out_tags new_owned protected /\
 below next(access_vars out_tags) /\Q out_tags next out ll=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf /\protected_call_effect before protected written).
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho s before loc fn es x T start pre post allocation regions primitive cert keep select upd code impl tags owned protected log Q final
 Policy Allocator RegionScope Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape[borrowed[Access[ProtectedApart ProtectedSub]]]Keep Run Valid.
 destruct(@exec_certified_allocation_source_call_prefix demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q final rho before owned borrowed
 Sound Model Wf Bound ExprVars Shape Access Keep Run Valid)
 as(rho1 & context & args & na & destination & logs & done & A1 & Le1 & B1 & Args & Dest & M1 & W1 & Eval & Address & Sh1 & Ac1 & Supported & CallRun & Vl1 & Vf1).
 assert(models(recursive_read_predicates canonical table nl)nl rho1 s before)as Old.
 { apply(@snapshot_agree _ _ rho rho1(freeze s)before(bounded_agreement Bound A1)),Model. }
 exists(terms_denote rho1 args),(denote rho1 destination); split; [exact Eval|]. split; [exact Address|]. split.
 - destruct Supported as[support[Sub Meaning]]; exists support; split; [exact Sub|].
   apply(@read_source_agree pre _ _ rho rho1 _ _ _ (bounded_agreement PreVars A1)); exact Meaning.
 - intros value middle Actual.
   assert(observed_contract_at(recursive_read_predicates canonical table nl)nl demand impl rho1 fn pre post)as Contract1.
   { eapply observed_contract_at_agree; [|exact Contract].
     apply(@bounded_agreement start _ rho rho1); [apply below_app; auto|exact A1]. }
   assert(forall logical remaining,subperm logical owned ->subperm remaining owned ->
   read_source_meaning(recursive_read_predicates canonical table nl)(supported_nl nl demand(wperm before))rho1(terms_denote rho1 args)before pre logical ->
   tagged_access_model(recursive_read_predicates canonical table nl)rho1 before(retained_call_tags(select context args na)tags)remaining borrowed ->
   disjoint logical(union_perm remaining borrowed) ->
   protected_call_effect before(union_perm(union_perm remaining borrowed)protected)middle /\exists returned,
   read_source_meaning(recursive_read_predicates canonical table nl)nl rho1(value::terms_denote rho1 args)middle post returned /\subperm returned(wperm middle) /\disjoint returned(union_perm(union_perm remaining borrowed)protected))as Fixed.
   { intros logical remaining Sub Rem Meaning Ret Apart.
     eapply Contract1; [| | |exact Meaning|exact Actual].
     - intros a H; apply(proj2(proj2(proj2 Ac1))); left; apply Sub,H.
     - intros a[Frame|Private]; [apply(proj2(proj2(proj2 Ret))),Frame|apply ProtectedSub,Private].
     - intros a Logical[Frame|Private]; [exact(Apart a Logical Frame)|exact(ProtectedApart a(Sub a Logical)Private)]. }
   unfold checked_certified_source_call in CallRun; cbn [addcheck] in CallRun.
   destruct(@checked_allocation_evidence_call_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
   rho1 context before middle tags owned borrowed protected args destination T pre post na allocation(regions context args na)primitive cert keep(select context args na)upd code s loc fn impl value _ Q done
   Policy Update Scope Old(@below_mono start na _ Le1 Bound)Args Dest Actual(fun Enabled=>Allocator _ _ _ _ Enabled Actual)M1 W1 B1(RegionScope context args na B1 Args)
   (@below_mono start na _ Le1 PreVars)(@below_mono start na _ Le1 PostVars)Sh1 Ac1 ProtectedApart ProtectedSub Fixed Keep CallRun Vf1)
   as(rho2 & next & out & written & out_tags & new_owned & ll & lf & A2 & Le2 & Write & B & M & W & Sh & Ac & Tb & End & Vl & Vf & Effect).
   exists rho2,next,out,written,out_tags,new_owned,ll,lf; split.
   + intros z Lt; rewrite(A2 z ltac:(lia)); exact(A1 z Lt).
   + split; [lia|]. split; [exact Write|]. split; [exact B|]. split; [exact M|]. split; [exact W|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; assumption.
Qed.

Theorem exec_certified_allocation_source_call_at_frame_post fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T start pre post allocation regions primitive cert keep select upd code impl tags owned borrowed log Q final after,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall values initial value returned,primitive=true ->impl fn values initial value returned ->allocator_effect allocation initial value returned) ->
 (forall context args next,bounded_state next context ->below next(terms_vars args) ->below next(allocation_region_vars(regions context args next))) ->
 observed_contract_at(recursive_read_predicates canonical table nl)nl demand impl rho fn pre post ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_runs impl rho before(PCall loc fn es x T)after ->
 observed_program_post(recursive_read_predicates canonical table nl)nl rho start after borrowed Q /\protected_call_effect before borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho s before loc fn es x T start pre post allocation regions primitive cert keep select upd code impl tags owned borrowed log Q final after
 Policy Allocator RegionScope Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid Actual.
 destruct(@exec_certified_allocation_source_call_at_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s before loc fn es x T start pre post allocation regions primitive cert keep select upd code impl tags owned borrowed log Q final Policy Allocator RegionScope Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid)
 as(values & address & Eval & Address & Supported & Returns).
 inversion Actual; subst.
 match goal with E:CallArguments.arguments_evaluate rho before es ?vs |- _ =>
 assert(values=vs)as Eq by(eapply arguments_evaluate_deterministic; [exact Eval|exact E]) end.
 subst values.
 match goal with E:wenv before x=Some ?a |- _ => assert(address=a)by congruence end.
 subst address.
 match goal with Step:impl fn _ before ?v ?middle |- _ =>
 destruct(Returns v middle Step)as(rho' & next & out & written & out_tags & new_owned & ll & lf & Agree & Le & Write & B & M & W & Sh & Ac & Tb & End & Vl & Vf & Effect) end.
 assert(written=after)by(eapply concrete_write_deterministic; eassumption); subst written.
 split; [|exact Effect].
 exists rho',next,out,out_tags,new_owned,ll,lf; split; [exact Agree|]. split; [lia|]. split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact End|]. split; assumption.
Qed.
