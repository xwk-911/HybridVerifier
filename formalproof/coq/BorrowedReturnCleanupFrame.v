From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 ScopeExitCPS ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds EvaluationHeapSound.
From HybridQCP Require Import BorrowedParameterCleanup.
Import ListNotations.
Set Implicit Arguments.
From HybridQCP Require Import BorrowedReturnCleanup.
From HybridQCP Require Import BorrowedScopeFrame.
Theorem return_borrowed_cleanup_frame_sound fuel canonical check table nl demand checker upd code loc bindings slots tags s w expression n rho saved log Q final owned borrowed :
 checker_sound(recursive_read_predicates canonical table nl)nl checker ->symcheck_sound canonical ->symcheck_sound check ->
 nl_footprint_local nl ->nl_demand_sound nl demand ->
 (forall id,verify_scoped_declaration canonical table nl demand id checker=true) ->
 (forall id args start,length args=read_predicate_arity(table id) ->below start(terms_vars args) ->
 source_exposure_coverage(recursive_read_predicates canonical table nl)nl owned_predicate_context args(read_predicate_body(table id))start) ->
 leave_updater_sound(recursive_read_predicates canonical table nl)nl upd ->leave_updater_scoped upd ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(cexpr_vars expression) ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 map snd tags=h(freeze s) ->tagged_access_model(recursive_read_predicates canonical table nl)rho w tags owned borrowed ->
 (forall tags next value,preserves_log(Q tags next value)) ->
 return_borrowed_cleanup fuel(recursive_read_predicates canonical table nl)check table upd code loc bindings slots tags s expression n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->
 exists rho' next value after out logs lf remaining out_tags,
 agrees_below n rho rho' /\n<=next /\below next(term_vars value) /\
 return_cleanup_executes rho w expression slots saved(denote rho' value)after /\
 models(recursive_read_predicates canonical table nl)nl rho' out after /\heap_wf(freeze out) /\bounded_state next out /\
 tagged_access_model(recursive_read_predicates canonical table nl)rho' after out_tags remaining borrowed /\
 (forall a,remaining a <->owned a /\~In a(map fst(cleanup_slot_values rho slots))) /\
 map snd out_tags=h(freeze out) /\below next(access_vars out_tags) /\
 Q out_tags next value out logs=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl logs /\log_valid(recursive_read_predicates canonical table nl)nl lf /\borrowed_memory_effect w borrowed after /\wenv after=saved.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expression Slots Bindings Env Shape Access Keep Run Valid.
 destruct(@return_borrowed_cleanup_sound fuel canonical check table nl demand checker upd code loc bindings slots tags s w expression n rho saved log Q final owned borrowed
 Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Expression Slots Bindings Env Shape Access Keep Run Valid)
 as(rho' & next & value & after & out & logs & lf & remaining & out_tags & Agree & Le & Value & Exec & M & W & B & Ac & Rem & Sh & Tb & End & Vl & Vf).
 exists rho',next,value,after,out,logs,lf,remaining,out_tags; split; [exact Agree|]. split; [exact Le|]. split; [exact Value|]. split; [exact Exec|].
 split; [exact M|]. split; [exact W|]. split; [exact B|]. split; [exact Ac|]. split; [exact Rem|]. split; [exact Sh|]. split; [exact Tb|]. split; [exact End|]. split; [exact Vl|]. split; [exact Vf|]. split.
 - eapply borrowed_cleanup_memory; [exact(proj2 Exec)|]. intros a H; apply(proj2(proj2(proj2 Ac))); right; exact H.
 - eapply parameters_cleanup_environment; exact(proj2 Exec).
Qed.
