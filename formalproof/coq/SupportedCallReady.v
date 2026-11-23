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
From HybridQCP Require Import ProgramExec PartitionedSourcePartialCall.
From HybridQCP Require Import ProgramContractReady.
From HybridQCP Require Import SupportedCallPrecondition.
From HybridQCP Require Import SupportedCallContinuation.
Theorem exec_supported_source_call_ready_sound fuel check actual_check table nl demand checker :
 checker_sound(recursive_read_predicates check table nl)nl checker ->symcheck_sound check ->symcheck_sound actual_check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration check table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
   source_exposure_coverage(recursive_read_predicates check table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T n pre post cert keep select upd code impl protected call_pre log Q final,
 policy_sound(recursive_read_predicates check table nl)cert ->
 (forall values logical,subperm logical(wperm before) ->read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical ->call_pre fn values before) ->
 source_partial_contract(recursive_read_predicates check table nl)nl impl fn protected pre post ->
 call_updater_sound(recursive_read_predicates check table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 source_selector_protected(recursive_read_predicates check table nl)nl protected select before ->
 models(recursive_read_predicates check table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state n s ->
 below n(flat_map cexpr_vars es) ->below n(read_formula_vars pre) ->below n(read_formula_vars post) ->
 (forall next,preserves_log(Q next)) ->
 exec_supported_source_call demand fuel check actual_check table nl cert keep upd code loc s fn es x T pre post select n log Q=(true,final) ->
 log_valid(recursive_read_predicates check table nl)nl final ->
 program_contract_ready call_pre impl rho before(PCall loc fn es x T) /\
 exists values address,CallArguments.arguments_evaluate rho before es values /\wenv before x=Some address /\
 (exists logical,subperm logical(wperm before) /\read_source_meaning(recursive_read_predicates check table nl)(supported_nl nl demand(wperm before))rho values before pre logical) /\
 (forall value middle,impl fn values before value middle ->exists rho' next out written ll lf,
 agrees_below n rho rho' /\n<next /\concrete_write middle address T value written /\
 models(recursive_read_predicates check table nl)nl rho' out written /\heap_wf(freeze out) /\bounded_state next out /\
 Q next out ll=(true,lf) /\log_valid(recursive_read_predicates check table nl)nl ll /\log_valid(recursive_read_predicates check table nl)nl lf).
Proof.
 intros Checker Sound ActualSound Local Demand Accepted Coverage rho s before loc fn es x T n pre post cert keep select upd code impl protected call_pre log Q final
 Policy Precondition Contract Update Scope Select Model Wf Bound ExprVars PreVars PostVars Keep Run Valid.
 destruct(@exec_supported_source_call_partial_sound fuel check actual_check table nl demand checker Checker Sound ActualSound Local Demand Accepted Coverage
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
