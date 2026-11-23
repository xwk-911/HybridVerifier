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
From HybridQCP Require Import CertifiedAllocationRegions CheckedRegionalObservedAllocatorCall.
From HybridQCPWork Require Import CertifiedObservedFactContractCall CertifiedObservedFactReturnCall CertifiedObservedAllocationCall CheckedCertifiedAllocationCall CheckedAllocationEvidenceCall.
Definition checked_certified_source_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive log Q :=
 let '(_,logs):=addcheck context loc(supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre)log in
 checked_allocation_evidence_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive logs Q.
Lemma checked_certified_source_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(checked_certified_source_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive log Q)).
Proof. intros Keep v Member; apply checked_allocation_evidence_call_keeps; [exact Keep|right; exact Member]. Qed.
Theorem checked_certified_source_call_precondition demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive log Q final rho w :
 models(recursive_read_predicates canonical table nl)nl rho context w ->(forall tags next,preserves_log(Q tags next)) ->
 checked_certified_source_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre)).
 change(checked_allocation_evidence_call demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive(vc::log)Q=(true,final))in Run.
 pose proof(@checked_allocation_evidence_call_keeps demand fuel canonical check table nl cert keep select upd code old tags context loc fn args destination T pre post start allocation regions primitive(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept]. exact(Valid rho w Model).
Qed.
Definition exec_certified_allocation_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q :=
 eval_arguments check s es start log(fun context args next ll=>
 match get_local x(gamma(freeze context))with
 |None=>(false,ll)
 |Some destination=>checked_certified_source_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next allocation(regions context args next)primitive ll Q end).
Lemma exec_certified_allocation_source_call_keeps demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q :
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(exec_certified_allocation_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q)).
Proof.
 intros Keep; apply eval_arguments_keeps_log; intros context args next ll v Member;
 destruct(get_local x(gamma(freeze context))); [apply checked_certified_source_call_keeps; assumption|exact Member].
Qed.
Theorem exec_certified_allocation_source_call_prefix demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q final rho w owned borrowed :
 symcheck_sound check ->models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_certified_allocation_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start allocation regions primitive log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho1 context args next destination ll lf,
 agrees_below start rho rho1 /\start<=next /\bounded_state next context /\below next(terms_vars args) /\below next(term_vars destination) /\
 models(recursive_read_predicates canonical table nl)nl rho1 context w /\heap_wf(freeze context) /\
 CallArguments.arguments_evaluate rho w es(terms_denote rho1 args) /\wenv w x=Some(denote rho1 destination) /\
 map snd tags=h(freeze context) /\tagged_access_model(recursive_read_predicates canonical table nl)rho1 w tags owned borrowed /\
 supported_exit_goal(recursive_read_predicates canonical table nl)nl demand args pre rho1 w /\
 checked_certified_source_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next allocation(regions context args next)primitive ll Q=(true,lf) /\
 log_valid(recursive_read_predicates canonical table nl)nl ll /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Sound Model Wf Bound Vars Shape Access Keep Run Valid.
 set(K:=fun context args next ll=>match get_local x(gamma(freeze context))with
 |None=>(false,ll)
 |Some destination=>checked_certified_source_call demand fuel canonical check table nl cert keep(select context args next)upd code s tags context loc fn args destination T pre post next allocation(regions context args next)primitive ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros context args next ll v Member; unfold K; destruct(get_local x(gamma(freeze context))); [apply checked_certified_source_call_keeps; assumption|exact Member]. }
 destruct(@eval_borrowed_arguments_sound es(recursive_read_predicates canonical table nl)nl rho check s w start tags owned borrowed log K final Sound Model Wf Bound Vars Shape Access KeepK Run Valid)
 as(rho1 & context & args & next & ll & lf & Agree & Le & B & Bt & M & W & Eval & Sh & Ac & Tb & End & Vl & Vf).
 unfold K in End; destruct(get_local x(gamma(freeze context)))as[destination|]eqn:Get; [|discriminate].
 exists rho1,context,args,next,destination,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact B|]. split; [exact Bt|].
 split; [eapply get_local_bounded; eauto|]. split; [exact M|]. split; [exact W|]. split; [exact Eval|].
 split; [eapply get_local_sound; [exact(proj1(proj2(proj2 M)))|exact Get]|].
 split; [exact Sh|]. split; [exact Ac|]. split; [eapply checked_certified_source_call_precondition; eauto|]. split; [exact End|]. split; assumption.
Qed.

