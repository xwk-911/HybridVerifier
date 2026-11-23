From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS PredicateConsume
 QuantifiedAssertions QuantifiedSupport ProductionBinders MixedAssertions ReadSourceAssertions ReadPredicateDeclarations RecursiveReadPredicates
 PredicateFormulaLocality NLFootprintSupport SupportedPredicateDeclarations ReadDeclarationSyntax SourceExposureCoverage
 DeclarationCPS ScopeExitCPS CallBounds ProduceCPS ParameterCleanup ParameterCleanupCPS FunctionReturnCleanup TaggedHeapPartition BorrowedAccessWrite BorrowedAccessBounds.
From HybridQCP Require Import BorrowedPreparedScope.
Import ListNotations.
Set Implicit Arguments.
Fixpoint cleanup_borrowed_parameters fuel pred check table upd code loc bindings slots tags s start log
 (Q:tagged_resources->nat->continuation) :=match slots with
 |[]=>Q tags start(restore_caller_state s bindings)log
 |(address,T)::rest=>leave_prepared_slot_cps fuel pred check table upd code loc bindings address T tags s start log
   (fun out_tags next out ll=>cleanup_borrowed_parameters fuel pred check table upd code loc bindings rest out_tags out next ll Q)
 end.
Lemma cleanup_borrowed_parameters_keeps fuel pred check table upd code loc bindings slots :forall tags s start log Q,
 (forall tags next,preserves_log(Q tags next)) ->forall v,In v log ->
 In v(snd(cleanup_borrowed_parameters fuel pred check table upd code loc bindings slots tags s start log Q)).
Proof.
 induction slots as[|[address T]rest IH]; intros tags s start log Q Keep v Member; cbn.
 - apply Keep,Member.
 - apply leave_prepared_slot_keeps; [intros out_tags next out ll; apply IH,Keep|exact Member].
Qed.
Theorem cleanup_borrowed_parameters_sound fuel canonical check table nl demand checker upd code loc bindings :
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
 Q out_tags next out logs=(true,lf) /\log_valid(recursive_read_predicates canonical table nl)nl logs /\log_valid(recursive_read_predicates canonical table nl)nl lf.
Proof.
 intros Checker Canonical Sound Local Demand Accepted Coverage Update Scoped.
 induction slots as[|[address T]rest IH]; intros tags s start w rho log Q final saved owned borrowed
 Model Wf Bound Slots Bindings Env Shape Access Keep Run Valid.
 - exists rho,start,(restore_caller_environment w saved),(restore_caller_state s bindings),log,final,owned,tags.
   split; [intros x Lt; reflexivity|]. split; [lia|]. split; [constructor|].
   split; [apply restore_caller_models; assumption|]. split; [exact Wf|].
   split; [apply empty_eta_bounded,with_gamma_bounded; assumption|]. split; [exact Access|].
   split; [intro a; cbn; tauto|]. split; [exact Shape|].
   split; [unfold access_vars; rewrite Shape; apply bound_h,Bound|]. split; [exact Run|]. split; [|exact Valid].
   eapply continuation_input_valid; [apply Keep|exact Run|exact Valid].
 - change(below start(term_vars address++cleanup_slot_vars rest))in Slots; apply below_app in Slots as[Addr Rest].
   cbn[cleanup_borrowed_parameters]in Run.
   destruct(@leave_prepared_slot_sound fuel canonical check table nl demand checker upd code loc bindings address T tags s start w rho log
   (fun out_tags next out ll=>cleanup_borrowed_parameters fuel(recursive_read_predicates canonical table nl)check table upd code loc bindings rest out_tags out next ll Q)
   final saved owned borrowed Checker Canonical Sound Local Demand Accepted Coverage Update Scoped Model Wf Bound Addr Bindings Env Shape Access
   ltac:(intros out_tags next out ll; apply cleanup_borrowed_parameters_keeps,Keep)Run Valid)
   as(rho1 & next & middle & out & ll & lf & remaining & out_tags & A1 & L1 & Leave & M1 & W1 & B1 & Access1 & Remaining & Shape1 & Tags1 & Step & Vl & Vf).
   assert(env_matches rho1 bindings saved)as Env1 by(eapply saved_bindings_agree; [exact(bounded_agreement Bindings A1)|exact Env]).
   destruct(IH out_tags out next middle rho1 ll Q lf saved remaining borrowed M1 W1 B1
     (@below_mono start next _ L1 Rest)(@below_mono start next _ L1 Bindings)Env1 Shape1 Access1 Keep Step Vf)
   as(rho2 & last & after & finished & logs & done & final_owned & final_tags & A2 & L2 & Cleanup & M2 & W2 & B2 & Access2 & Removed & Shape2 & Tags2 & End & Vl2 & Vf2).
   assert(cleanup_slot_values rho rest=cleanup_slot_values rho1 rest)as Values by(apply cleanup_slot_values_agree; exact(bounded_agreement Rest A1)).
   rewrite <-Values in Cleanup,Removed.
   exists rho2,last,after,finished,logs,done,final_owned,final_tags; split.
   + intros x Lt; rewrite(A2 x ltac:(lia)); exact(A1 x Lt).
   + split; [lia|]. split; [econstructor; [exact Leave|exact Cleanup]|].
     split; [exact M2|]. split; [exact W2|]. split; [exact B2|]. split; [exact Access2|]. split.
     * intro a; rewrite Removed,Remaining; cbn[cleanup_slot_values map fst In]; intuition congruence.
     * split; [exact Shape2|]. split; [exact Tags2|]. split; [exact End|]. split; assumption.
Qed.
