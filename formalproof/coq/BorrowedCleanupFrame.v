From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 DeclarationCPS ScopeExitCPS CallBounds ProduceCPS ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedScope.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedParameterCleanup.
From HybridQCP Require Import BorrowedScopeFrame.
Theorem cleanup_borrowed_parameters_frame_sound fuel canonical check table nl demand checker upd code loc bindings :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args n,length args=read_predicate_arity(table id) ->below n(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))n) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 forall slots tags s start w rho log Q final saved owned borrowed,
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state start s ->
 below start(cleanup_slot_vars slots) ->below start(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next,preserves_log(Q tags next)) ->
 cleanup_borrowed_parameters fuel(recursive_read_predicates canonical table nl)check table upd code loc bindings slots tags s start log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next after out logs lf remaining out_tags,
 agrees_below start rho rho' /\start<=next /\parameters_cleanup w(cleanup_slot_values rho slots)saved after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho' after out_tags remaining borrowed /\
 (forall a,remaining a <->owned a /\~In a(map fst(cleanup_slot_values rho slots))) /\
 map snd out_tags=h(freeze out) /\below next(access_vars out_tags) /\
 Q out_tags next out logs=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl logs /\log_valid(recursive_read_predicates canonical table nl)nl lf /\borrowed_memory_effect w borrowed after /\wenv after=saved.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped slots tags s start w rho log Q final saved owned borrowed Model Wf Bound Slots Bindings Env Shape Access Keep Run Valid.
 destruct(@cleanup_borrowed_parameters_sound fuel canonical check table nl demand checker upd code loc bindings
 Checker Canonical Sound Local Demand Accepted Coverage Update Scoped slots tags s start w rho log Q final saved owned borrowed Model Wf Bound Slots Bindings Env Shape Access Keep Run Valid)
 as(rho' & next & after & out & logs & lf & remaining & out_tags & Agree & Le & Cleanup & M & W & B & Ac & Rem & Sh & Tb & End & Vl & Vf).
 exists rho',next,after,out,logs,lf,remaining,out_tags; split; [exact Agree|]. split; [exact Le|]. split; [exact Cleanup|].
 split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Ac|]. split; [exact Rem|]. split; [exact Sh|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; [exact Vf|]. split.
 - eapply borrowed_cleanup_memory; [exact Cleanup|]. intros a H; apply(proj2(proj2(proj2 Ac))); right; exact H.
 - eapply parameters_cleanup_environment; exact Cleanup.
Qed.
