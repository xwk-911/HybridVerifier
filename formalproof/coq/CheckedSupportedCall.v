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
From HybridQCP Require Import PartitionedTaggedSource PartitionedTaggedCall TaggedSourceCallFrame TaggedSourceProduction CallBoundary HybridCallBoundary.
From HybridQCP Require Import Expressions MemoryFrame PartitionedSourceContractCall TemplateCall ReturnCall WriteCPS WriteBounds CallBounds.
From HybridQCP Require Import PartitionedSourceReturn FreshCall.
From HybridQCP Require Import PartitionedSourceTemplateCall CallArguments ConditionalEval.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceCall PartitionedSourcePreconditions.
From HybridQCP Require Import PartitionedSourcePartialContract.
From HybridQCP Require Import SupportedSourceExit SupportedCallPrecondition.
From HybridQCP Require Import CheckedSupportedTemplate.
From HybridQCP Require Import ProjectedCallRelation.
Definition exec_checked_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q :=
 eval_arguments actual_check s es n log(fun argstate args next ll=>
 match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>checked_supported_template_call demand fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
Lemma exec_checked_supported_source_call_keeps demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(exec_checked_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q)).
Proof.
 intros Keep; apply eval_arguments_keeps_log; intros argstate args next ll v Member;
 destruct(get_local x(gamma(freeze argstate))); [apply checked_supported_template_call_keeps; assumption|exact Member].
Qed.
Theorem exec_checked_supported_source_call_precondition demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q final rho before :
 symcheck_sound actual_check ->models(recursive_read_predicates check table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->(forall next,preserves_log(Q next)) ->
 exec_checked_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists values address logical,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical.
Proof.
 intros Sound Model Wf Bound ExprVars PreVars Keep Run Valid.
 set(K:=fun argstate args next ll=>match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>checked_supported_template_call demand fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros argstate args next ll v Member; unfold K; destruct(get_local x(gamma(freeze argstate)));
   [apply checked_supported_template_call_keeps; assumption|exact Member]. }
 destruct(@eval_arguments_sound es(recursive_read_predicates check table nl)nl rho actual_check s before n log K final
 Sound Model Wf Bound ExprVars KeepK Run Valid)
 as(rho1 & argstate & args & na & logs & done & Agree & Le & ArgBound & ArgsBound & ArgModel & ArgWf & Eval & CallRun & VL & VF).
 unfold K in CallRun; destruct(get_local x(gamma(freeze argstate)))as[destination|]eqn:Get; [|discriminate].
 destruct(@checked_supported_template_call_precondition demand fuel check actual_check table nl cert keep(select argstate args na)upd code s argstate loc fn args destination T na pre post logs Q done rho1 before ArgModel Keep CallRun VF)
 as[logical[Sub Meaning]].
 exists(terms_denote rho1 args),(denote rho1 destination),logical; split; [exact Eval|]. split.
 - eapply get_local_sound; [exact(proj1(proj2(proj2 ArgModel)))|exact Get].
 - split; [exact Sub|].
   apply(@read_source_agree pre(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho rho1(terms_denote rho1 args)before logical(bounded_agreement PreVars Agree)),Meaning.
Qed.
Theorem exec_checked_supported_source_call_partial_sound frame fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T n pre post cert keep select upd code impl protected log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 supported_source_partial_contract(recursive_read_predicates check table nl)nl demand(frame_projected_returns frame impl) fn protected pre post ->
 call_updater_sound(recursive_read_predicates check table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 source_selector_protected(recursive_read_predicates check table nl)nl protected select before ->
 models(recursive_read_predicates check table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->below n(read_formula_vars post) ->
 (forall next,preserves_log(Q next)) ->
 exec_checked_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists values address,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 (exists logical,subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical) /\
 (forall value middle,frame_projected_returns frame impl fn values before value middle ->exists rho' next out written ll lf,
 agrees_below n rho rho' /\n<next /\concrete_write middle address T value written /\
 models(recursive_read_predicates check table nl)nl rho' out written /\heap_wf(freeze out) /\bounded_state next out /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf).
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s before loc fn es x T n pre post cert keep select upd code impl protected log Q final
 Policy Contract Update Scope Select Model Wf Bound ExprVars PreVars PostVars Keep Run Valid.
 set(K:=fun argstate args next ll=>match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>checked_supported_template_call demand fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros argstate args next ll v Member; unfold K; destruct(get_local x(gamma(freeze argstate)));
 [apply checked_supported_template_call_keeps; assumption|exact Member]. }
 destruct(@eval_arguments_sound es(recursive_read_predicates check table nl)nl rho actual_check s before n log K final
 ActualSound Model Wf Bound ExprVars KeepK Run Valid)
 as(rho1 & argstate & args & na & logs & done & Agree1 & Le & ArgBound & ArgsBound & ArgModel & ArgWf & Eval & CallRun & VL & VF).
 unfold K in CallRun; destruct(get_local x(gamma(freeze argstate)))as[destination|]eqn:Get; [|discriminate].
 assert(below na(term_vars destination))as DestBound by(eapply get_local_bounded; eassumption).
 assert(wenv before x=Some(denote rho1 destination))as Address.
 { eapply get_local_sound; [exact(proj1(proj2(proj2 ArgModel)))|exact Get]. }
 assert(models(recursive_read_predicates check table nl)nl rho1 s before)as Old.
 { apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho rho1(freeze s)before(bounded_agreement Bound Agree1)),Model. }
 exists(terms_denote rho1 args),(denote rho1 destination); split; [exact Eval|]; split; [exact Address|]. split.
 - destruct(@checked_supported_template_call_precondition demand fuel check actual_check table nl cert keep(select argstate args na)upd code s argstate loc fn args destination T na pre post logs Q done rho1 before ArgModel Keep CallRun VF)
   as[logical[Sub Meaning]]. exists logical; split; [exact Sub|].
   apply(@read_source_agree pre(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho rho1(terms_denote rho1 args)before logical(bounded_agreement PreVars Agree1)),Meaning.
 - intros value middle Step.
 assert(forall rho2,agrees_below na rho1 rho2 ->private_resources(recursive_read_predicates check table nl)rho2 before
 (select argstate args na)(protected(terms_denote rho1 args)before))as Private.
 { intros rho2 Agree.
   rewrite(@terms_agree rho1 rho2 args(bounded_agreement ArgsBound Agree)).
   apply Select with(next:=na); [|exact ArgBound|exact ArgsBound].
   apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho1 rho2(freeze argstate)before(bounded_agreement ArgBound Agree)),ArgModel. }
 destruct(@checked_supported_template_call_partial_sound frame fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 s argstate before middle value loc fn args destination T na pre post cert keep(select argstate args na)upd code impl protected logs Q done
 Policy Contract Update Scope Private Old ArgModel ArgWf(@below_mono n na _ Le Bound)ArgBound ArgsBound DestBound
 (@below_mono n na _ Le PreVars)(@below_mono n na _ Le PostVars)Keep CallRun VF Step)
 as(rho2 & next & out & written & ll & lf & Agree2 & Lt & OutBound & Write & Out & OutWf & QRun & Vll & Vlf).
 exists rho2,next,out,written,ll,lf; split; [intros y Hy; rewrite(Agree2 y ltac:(lia)); apply Agree1,Hy|];
 split; [lia|]; split; [exact Write|]; split; [exact Out|]; split; [exact OutWf|]; split; [exact OutBound|]; split; [exact QRun|]; split; assumption.
Qed.

From HybridQCP Require Import ProgramExec ProgramContractReady.
Theorem exec_checked_supported_source_call_ready_sound frame fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T n pre post cert keep select upd code impl protected call_pre log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 (forall values logical,subperm logical(wperm before) ->read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical ->call_pre fn values before) ->
 supported_source_partial_contract(recursive_read_predicates check table nl)nl demand(frame_projected_returns frame impl) fn protected pre post ->
 call_updater_sound(recursive_read_predicates check table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 source_selector_protected(recursive_read_predicates check table nl)nl protected select before ->
 models(recursive_read_predicates check table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->below n(read_formula_vars post) ->
 (forall next,preserves_log(Q next)) ->
 exec_checked_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 program_contract_ready call_pre(frame_projected_returns frame impl) rho before(PCall loc fn es x T) /\
 exists values address,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 (exists logical,subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical) /\
 (forall value middle,frame_projected_returns frame impl fn values before value middle ->exists rho' next out written ll lf,
 agrees_below n rho rho' /\n<next /\concrete_write middle address T value written /\
 models(recursive_read_predicates check table nl)nl rho' out written /\heap_wf(freeze out) /\bounded_state next out /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf).
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s before loc fn es x T n pre post cert keep select upd code impl protected call_pre log Q final
 Policy Precondition Contract Update Scope Select Model Wf Bound ExprVars PreVars PostVars Keep Run Valid.
 destruct(@exec_checked_supported_source_call_partial_sound frame fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho s before loc fn es x T n pre post cert keep select upd code impl protected log Q final
 Policy Contract Update Scope Select Model Wf Bound ExprVars PreVars PostVars Keep Run Valid)
 as(values & address & Args & Env & SourcePre & All).
 split.
 - exists values,address; split; [exact Args|]. split; [exact Env|]. split.
   + destruct SourcePre as[logical[Sub Meaning]]; eapply Precondition; eassumption.
   + intros value middle Call; destruct(All value middle Call)as(rho' & next & out & written & ll & lf & Agree & Le & Write & Rest).
     exists written; exact Write.
 - exists values,address; split; [exact Args|]. split; [exact Env|]. split; assumption.
Qed.
