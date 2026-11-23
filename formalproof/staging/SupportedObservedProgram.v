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
From HybridQCP Require Import BorrowedSourceCallEntry.
From HybridQCP Require Import BorrowedSourceCallSound.
From HybridQCP Require Import ProgramExec BorrowedProgram.
From HybridQCP Require Import BorrowedSourceCallFrame.
From HybridQCP Require Import BorrowedProgramAssignment BorrowedSourceProgramSound WriteCPS.
From HybridQCPWork Require Import ObservedSupportedCallFrame SupportedObservedSourceCall.
From HybridQCP Require Import ObservedReadPartition ObservedSourceCall ObservedAssignmentFrame ObservedProgramFrameSound.
Theorem exec_supported_observed_source_call_frame_post fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final after,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn pre post ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)upd ->call_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s before ->heap_wf(freeze s) ->bounded_state start s ->
 below start(flat_map cexpr_vars es) ->below start(read_formula_vars pre) ->below start(read_formula_vars post) ->
 map snd tags=h(freeze s) ->observed_access_model(recursive_read_predicates canonical table nl)rho before tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_source_call demand fuel canonical check table nl cert keep select upd code tags s loc fn es x T pre post start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 program_runs impl rho before(PCall loc fn es x T)after ->
 observed_program_post(recursive_read_predicates canonical table nl)nl rho start after borrowed Q /\protected_call_effect before borrowed after.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final after
 Policy Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid Actual.
 destruct(@exec_supported_observed_source_call_partial_sound fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s before loc fn es x T start pre post cert keep select upd code impl tags owned borrowed log Q final Policy Contract Update Scope Model Wf Bound ExprVars PreVars PostVars Shape Access Keep Run Valid)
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
Definition supported_observed_access_call demand fuel canonical check table nl cert keep select upd code pre post :access_call_executor :=
 fun loc fn es x T tags s n log Q=>exec_supported_observed_source_call demand fuel canonical check table nl cert keep(select fn)upd code tags s loc fn es x T(pre fn)(post fn)n log Q.
Lemma supported_observed_access_call_keeps demand fuel canonical check table nl cert keep select upd code pre post :
 access_call_keeps(supported_observed_access_call demand fuel canonical check table nl cert keep select upd code pre post).
Proof. intros loc fn es x T tags s n log Q Keep; apply exec_supported_observed_source_call_keeps,Keep. Qed.
Definition exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post :=
 exec_access_program check
 (prepared_access_assignment fuel(recursive_read_predicates canonical table nl)check table write_update code)
 (supported_observed_access_call demand fuel canonical check table nl cert keep select call_update code pre post).
Theorem exec_supported_observed_program_frame_preserves fuel canonical check table nl demand checker :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args origin,length args=read_predicate_arity(table id) ->below origin(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))origin) ->
 forall impl pre post cert keep select write_update call_update code,
 policy_sound(recursive_read_predicates canonical table nl)cert ->
 (forall fn,observed_supported_partial_contract(recursive_read_predicates canonical table nl)nl demand impl fn(pre fn)(post fn)) ->
 write_updater_sound(recursive_read_predicates canonical table nl)nl write_update ->write_updater_scoped write_update ->
 call_updater_sound(recursive_read_predicates canonical table nl)nl(interpreted_call impl)call_update ->call_updater_scoped call_update ->
 forall p rho w after tags s n log Q final owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(source_access_program_vars pre post p) ->map snd tags=h(freeze s) ->
 observed_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 exec_supported_observed_program demand fuel canonical check table nl cert keep select write_update call_update code pre post tags s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_runs impl rho w p after ->
 observed_framed_post(recursive_read_predicates canonical table nl)nl rho n w after borrowed Q.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage impl pre post cert keep select write_update call_update code Policy Contracts WriteUpdate WriteScope CallUpdate CallScope.
 apply exec_observed_access_program_preserves.
 - exact Sound.
 - apply prepared_access_assignment_keeps.
 - apply supported_observed_access_call_keeps.
 - intros loc lhs rhs T rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Lhs Rhs].
   inversion Actual; subst.
   destruct(@exec_observed_assignment_sound fuel canonical check table nl demand checker write_update code loc tags s w lhs rhs T n log Q final rho owned borrowed
   Checker Canonical Sound Local Demand Accepted Coverage WriteUpdate WriteScope Model Wf Bound Shape Access Lhs Rhs Keep Run Valid)
   as(rho1 & next & out & after1 & ll & lf & out_tags & Agree & Le & Exec & M & W & B & Ac & Tb & Sh & End & Vl & Vf & Effect).
   assert(after1=after)by(eapply assignment_deterministic; eassumption); subst after1.
   split; [|exact Effect]. exists rho1,next,out,out_tags,owned,ll,lf; split; [exact Agree|]. split; [exact Le|]. split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Sh|]. split; [exact Ac|]. split; [exact End|]. split; assumption.
 - intros loc fn es x T rho w after tags s n log Q final owned borrowed Model Wf Bound Vars Shape Access Keep Run Valid Actual.
   cbn[source_access_program_vars]in Vars; apply below_app in Vars as[Expr Specs]; apply below_app in Specs as[Pre Post].
   exact(@exec_supported_observed_source_call_frame_post fuel canonical check table nl demand checker Checker Canonical Sound Local Demand Accepted Coverage
 rho s w loc fn es x T n(pre fn)(post fn)cert keep(select fn)call_update code impl tags owned borrowed log Q final after
 Policy(Contracts fn)CallUpdate CallScope Model Wf Bound Expr Pre Post Shape Access Keep Run Valid Actual).
Qed.
