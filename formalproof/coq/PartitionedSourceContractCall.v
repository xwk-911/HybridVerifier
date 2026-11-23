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
Import ListNotations.
Set Implicit Arguments.
Definition partitioned_source_contract_call fuel check actual_check table nl cert keep select context pre_env pre post_env post start loc log Q :=
 consume_partitioned_call_pre fuel check actual_check table nl cert keep select context pre_env pre start loc log
 (fun next residual ll=>produce_tagged_source fuel check actual_check table nl residual post_env post next loc ll Q).
Lemma partitioned_source_contract_call_keeps fuel check actual_check table nl cert keep select context pre_env pre post_env post start loc log Q :
 (forall next,preserves_log(Q next)) ->forall v,In v log ->
 In v(snd(partitioned_source_contract_call fuel check actual_check table nl cert keep select context pre_env pre post_env post start loc log Q)).
Proof. intros Keep; apply consume_partitioned_call_pre_keeps; intros next residual ll; apply produce_tagged_source_keeps,Keep. Qed.
Theorem partitioned_source_contract_call_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho context before after pre_env pre post_env post start cert keep select loc log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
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
 partitioned_source_contract_call fuel check actual_check table nl cert keep select context pre_env pre post_env post start loc log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 exists rho' next out ll lf,agrees_below start rho rho' /\start<=next /\bounded_state next out /\
 models(recursive_read_predicates check table nl)nl rho' out after /\heap_wf(freeze out) /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf.
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho context before after pre_env pre post_env post start cert keep select loc log Q final
 Policy Model Wf Bound PreEnv PreVars PostEnv PostVars Contract Keep Run Valid.
 destruct(@consume_partitioned_call_pre_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho context before pre_env pre start cert keep select loc log
 (fun next residual ll=>produce_tagged_source fuel check actual_check table nl residual post_env post next loc ll Q)final
 Policy Model Wf Bound PreEnv PreVars ltac:(intros next residual ll; apply produce_tagged_source_keeps,Keep)Run Valid)
 as(owned & logical & private & reads & Formula & Sub & Trace & Source & Private & Apart & Frame).
 destruct Frame as(rho1 & next & residual & logs & done & Agree1 & Le1 & ResidualBound & SubTarget & ResidualWf & Empty & PrivateOld & Retained & Across & Produce & VL & VF).
 assert(subperm logical(wperm before))as LogicalSub by(intros a Own; apply SubTarget; right; exact Own).
 assert(subperm private(wperm before))as PrivateSub by(intros a Own; exact(proj1(Retained a Own))).
 destruct(Contract logical private LogicalSub PrivateSub Source Private Apart)as[Effect[returned[Post[SubReturned Separate]]]].
 destruct(Across after Effect)as[AfterModel[AfterHeap AfterSub]].
 assert(read_source_meaning(recursive_read_predicates check table nl)nl rho1(map(denote rho1)post_env)after post returned)as Post1.
 { change(read_source_meaning(recursive_read_predicates check table nl)nl rho1(terms_denote rho1 post_env)after post returned).
   rewrite <-(@terms_agree rho rho1 post_env(bounded_agreement PostEnv Agree1)).
   apply(@read_source_agree post(recursive_read_predicates check table nl)nl rho rho1(terms_denote rho post_env)after returned
   (bounded_agreement PostVars Agree1)); exact Post. }
 destruct(@produce_tagged_source_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
 rho1(call_post_boundary residual)after post_env post next returned private loc logs Q done AfterModel ResidualWf ResidualBound
 (@below_mono start next _ Le1 PostEnv)(@below_mono start next _ Le1 PostVars)Post1 AfterHeap AfterSub SubReturned Separate Keep Produce VF)
 as(post_reads & rho2 & last & out & ll & lf & PostTrace & Agree2 & Le2 & OutBound & Out & OutWf & Heap & QRun & Vll & Vlf).
 exists rho2,last,out,ll,lf; split.
 - intros x Lt; rewrite(Agree2 x ltac:(lia)); exact(Agree1 x Lt).
 - split; [lia|]; split; [exact OutBound|]; split; [exact Out|]; split; [exact OutWf|]; split; [exact QRun|]; split; assumption.
Qed.
