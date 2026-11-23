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
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import ProjectedCallRelation.
From HybridQCP Require Import CheckedProjectedReturn.
Definition checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q :=
 partitioned_source_contract_call fuel check actual_check table nl cert keep select context pre_env pre post_env post start(call_location event)log
 (fun next returned ll=>checked_projected_template_return demand(recursive_read_predicates check table nl)actual_check upd code old event next returned ll Q).
Lemma checked_projected_source_return_keeps demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q)).
Proof. intros Keep; apply partitioned_source_contract_call_keeps; intros next returned ll; apply checked_projected_template_return_keeps,Keep. Qed.
Theorem checked_projected_source_return_sound frame fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho old context before after pre_env pre post_env post start cert keep select upd code event impl log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 call_updater_sound(recursive_read_predicates check table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates check table nl)nl rho old before ->bounded_state start old ->
 below start(terms_vars(call_arguments event)) ->below start(term_vars(call_destination event)) ->below start(term_vars(call_result event)) ->
 interpreted_call(frame_projected_returns frame impl)rho event before after ->
 models(recursive_read_predicates check table nl)nl rho context before ->heap_wf(freeze context) ->bounded_state start context ->
 below start(terms_vars pre_env) ->below start(read_formula_vars pre) ->
 below start(terms_vars post_env) ->below start(read_formula_vars post) ->
 (forall logical private,subperm logical(wperm before) ->subperm private(wperm before) ->
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)pre_env)before pre logical ->
 heap_meaning(recursive_read_predicates check table nl)rho(h(freeze(selected_private_context select context)))(wmem before)private ->
 disjoint logical private ->
 protected_call_effect before private after /\exists returned,
 read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)post_env)after post returned /\
 subperm returned(wperm after) /\disjoint returned private) ->
 (forall next,preserves_log(Q next)) ->
 checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out written ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 concrete_write after(denote rho(call_destination event))(call_destination_type event)(denote rho(call_result event))written /\
 models(recursive_read_predicates check table nl)nl rho' out written /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho old context before after pre_env pre post_env post start cert keep select upd code event impl log Q final
 Policy Update Scope Old OldBound Args Destination Value Step Model Wf Bound PreEnv PreVars PostEnv PostVars Contract Keep Run Valid.
 destruct(@partitioned_source_contract_call_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context before after pre_env pre post_env post start cert keep select(call_location event)log
 (fun next returned ll=>checked_projected_template_return demand(recursive_read_predicates check table nl)actual_check upd code old event next returned ll Q)final
 Policy Model Wf Bound PreEnv PreVars PostEnv PostVars Contract
 ltac:(intros next returned ll; apply checked_projected_template_return_keeps,Keep)Run Valid)
 as(rho1 & next & returned & logs & done & Agree & Le & ReturnedBound & Returned & ReturnedWf & WriteRun & VL & VF).
 assert(models(recursive_read_predicates check table nl)nl rho1 old before)as Old1.
 { apply(@snapshot_agree(recursive_read_predicates check table nl)nl rho rho1(freeze old)before(bounded_agreement OldBound Agree)),Old. }
 assert(interpreted_call(frame_projected_returns frame impl)rho1 event before after)as Step1.
 { unfold interpreted_call in *.
   rewrite <-(@terms_agree rho rho1(call_arguments event)(bounded_agreement Args Agree)),
   (@term_below_agree start rho rho1(call_result event)Value Agree); exact Step. }
 destruct(@checked_projected_template_return_sound demand frame(recursive_read_predicates check table nl)nl rho1 actual_check upd code old event next returned before after impl logs Q done
 ActualSound(@recursive_read_predicates_local check table nl Local)Demand Update Scope Old1 Returned Step1 ReturnedWf
 (@below_mono start next _ Le OldBound)ReturnedBound(@below_mono start next _ Le Args)
 (@below_mono start next _ Le Destination)(@below_mono start next _ Le Value)Keep WriteRun VF)
 as(out & written & ll & Write & Out & OutWf & OutBound & QRun & Vll).
 rewrite(@term_below_agree start rho rho1(call_destination event)Destination Agree),
 (@term_below_agree start rho rho1(call_result event)Value Agree)in Write.
 exists rho1,next,out,written,ll,done; split; [exact Agree|]; split; [exact Le|]; split; [exact OutBound|];
 split; [exact Write|]; split; [exact Out|]; split; [exact OutWf|]; split; [exact QRun|]; split; assumption.
Qed.
Theorem checked_projected_source_return_pre demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q final rho before :
 symcheck_sound check ->models(recursive_read_predicates check table nl)nl rho context before ->bounded_state start context ->
 below start(terms_vars pre_env) ->below start(read_formula_vars pre) ->(forall next,preserves_log(Q next)) ->
 checked_projected_source_return demand fuel check actual_check table nl cert keep select upd code old context event pre_env pre post_env post start log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists logical,subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)nl rho(map(denote rho)pre_env)before pre logical.
Proof.
 intros Sound Model Bound Env Vars Keep Run Valid.
 destruct(@partitioned_tagged_source_evidence fuel check actual_check table nl cert keep select context pre_env pre start(call_location event)log
 (fun out ll=>produce_tagged_source fuel check actual_check table nl(call_post_boundary out)post_env post
 (tagged_continuation_bound start out)(call_location event)ll
 (fun next returned logs=>checked_projected_template_return demand(recursive_read_predicates check table nl)actual_check upd code old event next returned logs Q))
 final rho before Model ltac:(intros out ll; apply produce_tagged_source_keeps; intros next returned logs; apply checked_projected_template_return_keeps,Keep)Run Valid)
 as[owned[Sub Formula]].
 destruct(@compiled_seeded_source_exact_footprint(recursive_read_predicates check table nl)nl rho check(selected_private_context select context)before pre_env pre start owned
 Sound(selected_private_context_model select Model)(selected_private_context_bounded select Bound)Env Vars Formula Sub)
 as(logical & private & reads & Trace & Private & Apart & Foot).
 exists logical; split; [intros x Own; apply Sub,Foot; auto|eapply source_value_trace_erases; exact Trace].
Qed.
