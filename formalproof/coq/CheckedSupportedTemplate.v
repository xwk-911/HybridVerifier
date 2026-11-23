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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import PartitionedSourceTemplateCall.

From HybridQCP Require Import CheckedProjectedSourceReturn ProjectedCallRelation SupportedSourceExit.
Definition supported_source_partial_contract pred nl demand (impl:function_semantics)fn(protected:list nat->world->permission)pre post :=
 forall rho values before logical,subperm logical(wperm before) ->
 read_source_meaning pred(supported_nl nl demand(wperm before))rho values before pre logical ->
 forall value middle,impl fn values before value middle ->exists returned,
 protected_call_effect before(protected values before)middle /\read_source_meaning pred nl rho(value::values)middle post returned /\
 subperm returned(wperm middle) /\disjoint returned(protected values before).
Definition checked_supported_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q :=
 let '(_,logs):=addcheck context loc(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)log in
 checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context
 (fresh_call_event loc fn args destination T n)args pre(Sym n::args)post(S n)logs Q.
Lemma checked_supported_template_call_keeps demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(checked_supported_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q)).
Proof. intros Keep v Member; apply checked_projected_source_return_keeps; [exact Keep|right; exact Member]. Qed.
Theorem checked_supported_template_call_precondition demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q final rho w :
 models(recursive_read_predicates check table nl)nl rho context w ->(forall next,preserves_log(Q next)) ->
 checked_supported_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre rho w.
Proof.
 intros Model Keep Run Valid.
 set(vc:=HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)).
 change(checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context
 (fresh_call_event loc fn args destination T n)args pre(Sym n::args)post(S n)(vc::log)Q=(true,final))in Run.
 pose proof(@checked_projected_source_return_keeps demand fuel check actual_check table nl cert keep select upd code old context
 (fresh_call_event loc fn args destination T n)args pre(Sym n::args)post(S n)(vc::log)Q Keep vc(or_introl eq_refl))as Kept.
 rewrite Run in Kept; cbn in Kept; apply Forall_forall with(x:=vc)in Valid; [|exact Kept]. exact(Valid rho w Model).
Qed.
Theorem checked_supported_template_call_partial_sound frame fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho old context before middle value loc fn args destination T n pre post cert keep select upd code impl protected log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 supported_source_partial_contract(recursive_read_predicates check table nl)nl demand(frame_projected_returns frame impl) fn protected pre post ->
 call_updater_sound(recursive_read_predicates check table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 (forall rho',agrees_below n rho rho' ->private_resources(recursive_read_predicates check table nl)rho' before select(protected(terms_denote rho args)before)) ->
 models(recursive_read_predicates check table nl)nl rho old before ->models(recursive_read_predicates check table nl)nl rho context before ->
 heap_wf(freeze context) ->bounded_state n old ->bounded_state n context ->below n(terms_vars args) ->below n(term_vars destination) ->
 below n(read_formula_vars pre) ->below n(read_formula_vars post) ->(forall next,preserves_log(Q next)) ->
 checked_supported_template_call demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->frame_projected_returns frame impl fn(terms_denote rho args)before value middle ->
 exists rho' next out written ll lf,agrees_below n rho rho' /\n<next /\bounded_state next out /\
 concrete_write middle(denote rho destination)T value written /\models(recursive_read_predicates check table nl)nl rho' out written /\
 heap_wf(freeze out) /\Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho old context before middle value loc fn args destination T n pre post cert keep select upd code impl protected log Q final
 Policy Contract Update Scope PrivatePolicy Old Model Wf OldBound Bound Args Destination PreVars PostVars Keep Run Valid Step.
 destruct(@checked_supported_template_call_precondition demand fuel check actual_check table nl cert keep select upd code old context loc fn args destination T n pre post log Q final rho before Model Keep Run Valid)
 as[supported_owned[SupportedSub SupportedPre]].
 change(checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context
 (fresh_call_event loc fn args destination T n)args pre(Sym n::args)post(S n)
 (HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)::log)Q=(true,final))in Run.
 set(rho1:=assign_symbol rho n value).
 assert(agrees_below n rho rho1)as Agree1 by apply fresh_return_agrees.
 assert(models(recursive_read_predicates check table nl)nl rho1 old before)as Old1.
 { apply fresh_preserves_full_snapshot; [apply below_no_self,OldBound|exact Old]. }
 assert(models(recursive_read_predicates check table nl)nl rho1 context before)as Model1.
 { apply fresh_preserves_full_snapshot; [apply below_no_self,Bound|exact Model]. }
 assert(terms_denote rho1 args=terms_denote rho args)as Args1 by(symmetry; apply terms_agree; exact(bounded_agreement Args Agree1)).
 assert(below(S n)(terms_vars(Sym n::args)))as ActualArgs.
 { cbn; intros x[<-|Member]; [lia|specialize(Args x Member); lia]. }
 assert(interpreted_call(frame_projected_returns frame impl)rho1(fresh_call_event loc fn args destination T n)before middle)as Step1.
 { unfold interpreted_call; cbn[fresh_call_event call_function call_arguments call_result]; rewrite Args1.
   unfold rho1; rewrite fresh_return_value; exact Step. }
 assert(forall logical private,subperm logical(wperm before) ->subperm private(wperm before) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho1(map(denote rho1)args)before pre logical ->
 heap_meaning(recursive_read_predicates check table nl)rho1(h(freeze(selected_private_context select context)))(wmem before)private ->
 disjoint logical private ->protected_call_effect before private middle /\exists returned,
 read_source_meaning(recursive_read_predicates check table nl)nl rho1(map(denote rho1)(Sym n::args))middle post returned /\
 subperm returned(wperm middle) /\disjoint returned private)as Contract1.
 { intros logical private SubLogical SubPrivate Source Heap Apart.
   assert(subperm private(protected(terms_denote rho args)before))as Protected.
   { eapply selected_private_is_protected; [exact(PrivatePolicy rho1 Agree1)|exact Heap]. }
   change(read_source_meaning(recursive_read_predicates check table nl)nl rho1(terms_denote rho1 args)before pre logical)in Source.
   rewrite Args1 in Source.
   assert(read_source_meaning(recursive_read_predicates check table nl)nl rho(terms_denote rho args)before pre logical)as Source0.
   { apply(@read_source_agree pre(recursive_read_predicates check table nl)nl rho rho1(terms_denote rho args)before logical(bounded_agreement PreVars Agree1)),Source. }
   destruct(Contract rho(terms_denote rho args)before supported_owned SupportedSub SupportedPre value middle Step)
   as(returned & Effect & Post & SubReturned & Separate).
   split; [eapply protected_effect_restrict; eassumption|]. exists returned; split.
   - change(read_source_meaning(recursive_read_predicates check table nl)nl rho1(denote rho1(Sym n)::terms_denote rho1 args)middle post returned).
     rewrite Args1; unfold rho1 at 2; rewrite fresh_return_value.
     apply(@read_source_agree post(recursive_read_predicates check table nl)nl rho rho1(value::terms_denote rho args)middle returned(bounded_agreement PostVars Agree1)),Post.
   - split; [exact SubReturned|intros a Owned Priv; apply(Separate a Owned),Protected,Priv]. }
 destruct(@checked_projected_source_return_sound frame fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1 old context before middle args pre(Sym n::args)post(S n)cert keep select upd code(fresh_call_event loc fn args destination T n)impl (HVC loc(freeze context)(supported_exit_goal(recursive_read_predicates check table nl)nl demand args pre)::log) Q final
 Policy Update Scope Old1(@below_mono n(S n)_ ltac:(lia)OldBound)(@below_mono n(S n)_ ltac:(lia)Args)
 (@below_mono n(S n)_ ltac:(lia)Destination)ltac:(intros x[<-|[]]; lia)Step1 Model1 Wf(@below_mono n(S n)_ ltac:(lia)Bound)
 (@below_mono n(S n)_ ltac:(lia)Args)(@below_mono n(S n)_ ltac:(lia)PreVars)ActualArgs
 (@below_mono n(S n)_ ltac:(lia)PostVars)Contract1 Keep Run Valid)
 as(rho2 & next & out & written & ll & lf & Agree2 & Le & OutBound & Write & Out & OutWf & QRun & VL & VF).
 cbn[fresh_call_event call_destination call_destination_type call_result]in Write.
 rewrite(@term_below_agree n rho rho1 destination Destination Agree1)in Write.
 unfold rho1 in Write; rewrite fresh_return_value in Write.
 exists rho2,next,out,written,ll,lf; split; [intros x Lt; rewrite(Agree2 x ltac:(lia)); apply Agree1,Lt|].
 split; [lia|]; split; [exact OutBound|]; split; [exact Write|]; split; [exact Out|]; split; [exact OutWf|]; split; [exact QRun|]; split; assumption.
Qed.
