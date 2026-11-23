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
Definition source_private_selector :=state->list term->nat->resource->bool.
Definition source_selector_protected pred nl protected(select:source_private_selector)before :=
 forall rho context args next,models pred nl rho context before ->bounded_state next context ->below next(terms_vars args) ->
 private_resources pred rho before(select context args next)(protected(terms_denote rho args)before).
From HybridQCP Require Import SupportedSourceExit.
Definition supported_source_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q :=
 let '(_,logs):=addcheck context loc(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)log in
 partitioned_source_template_call fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post logs Q.
Lemma supported_source_template_call_keeps demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(supported_source_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q)).
Proof. intros Keep v Member; apply partitioned_source_template_call_keeps; [exact Keep|right; exact Member]. Qed.
Theorem supported_source_template_call_precondition demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q final rho w :
 models(recursive_read_predicates check table nl)nl rho context w ->(forall next,preserves_log(Q next)) ->
 supported_source_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)).
 change(partitioned_source_template_call fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post(vc::log)Q=(true,final))in Run.
 pose proof(@partitioned_source_template_call_keeps fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept].
 exact(Valid rho w Model).
Qed.
Definition exec_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q :=
 eval_arguments actual_check s es n log(fun argstate args next ll=>
 match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>supported_source_template_call demand fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
Lemma exec_supported_source_call_keeps demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(exec_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q)).
Proof.
 intros Keep; apply eval_arguments_keeps_log; intros argstate args next ll v Member;
 destruct(get_local x(gamma(freeze argstate))); [apply supported_source_template_call_keeps; assumption|exact Member].
Qed.
Theorem exec_supported_source_call_precondition demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q final rho before :
 symcheck_sound actual_check ->models(recursive_read_predicates check table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->(forall next,preserves_log(Q next)) ->
 exec_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists values address logical,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical.
Proof.
 intros Sound Model Wf Bound ExprVars PreVars Keep Run Valid.
 set(K:=fun argstate args next ll=>match get_local x(gamma(freeze argstate))with
 |None=>(false,ll)
 |Some destination=>supported_source_template_call demand fuel check actual_check table nl cert keep(select argstate args next)upd code s argstate
 loc fn args destination T next pre post ll Q end).
 assert(arguments_keeps_log K)as KeepK.
 { intros argstate args next ll v Member; unfold K; destruct(get_local x(gamma(freeze argstate)));
   [apply supported_source_template_call_keeps; assumption|exact Member]. }
 destruct(@eval_arguments_sound es(recursive_read_predicates check table nl)nl rho actual_check s before n log K final
 Sound Model Wf Bound ExprVars KeepK Run Valid)
 as(rho1 & argstate & args & na & logs & done & Agree & Le & ArgBound & ArgsBound & ArgModel & ArgWf & Eval & CallRun & VL & VF).
 unfold K in CallRun; destruct(get_local x(gamma(freeze argstate)))as[destination|]eqn:Get; [|discriminate].
 destruct(@supported_source_template_call_precondition demand fuel check actual_check table nl cert keep(select argstate args na)upd code s argstate loc fn args destination T na pre post logs Q done rho1 before ArgModel Keep CallRun VF)
 as[logical[Sub Meaning]].
 exists(terms_denote rho1 args),(denote rho1 destination),logical; split; [exact Eval|]. split.
 - eapply get_local_sound; [exact(proj1(proj2(proj2 ArgModel)))|exact Get].
 - split; [exact Sub|].
   apply(@read_source_agree pre(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho rho1(terms_denote rho1 args)before logical(bounded_agreement PreVars Agree)),Meaning.
Qed.
