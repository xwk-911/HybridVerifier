From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume TemplateCall
 ReadSourceAssertions BorrowedTree BorrowedProgram ObservedReadPartition ObservedProgramFrameSound ObservedTreeReadiness
 TaggedSourceTree RecursiveLoopPrefixes BorrowedLoopCutpoints HybridEffects SupportedObservedTreeEffects SupportedObservedLoopResources.
From HybridQCPWork Require Import ObservedContractValuation.
Import ListNotations.
Set Implicit Arguments.
Definition scoped_observed_tree_correct pred nl demand impl pre post p(run:access_tree_executor) :=
 forall rho w after tags s n log Q final owned protected,
 observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post p) ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post p) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 tagged_tree_runs impl rho w p after ->observed_framed_post pred nl rho n w after protected Q.
Definition scoped_observed_tree_calls_checker pred nl demand impl pre post p(run:access_tree_executor) :=
 forall rho w tags s n log Q final owned protected,
 observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post p) ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(borrowed_tree_vars pre post p) ->
 map snd tags=h(freeze s) ->observed_access_model pred rho w tags owned protected ->
 (forall tags next,preserves_log(Q tags next)) ->run tags s n log Q=(true,final) ->log_valid pred nl final ->
 supported_tree_calls_ready pred nl demand pre impl rho w p.
Definition contextual_tree_runs pred nl demand impl pre post body rho w after :=
 tagged_tree_runs impl rho w body after /\observed_contract_context pred nl demand impl pre post rho(borrowed_tree_vars pre post body).
Lemma contextual_tree_runs_agree pred nl demand impl pre post body rho rho' w after :
 agree_on(borrowed_tree_vars pre post body)rho rho' ->contextual_tree_runs pred nl demand impl pre post body rho w after ->
 contextual_tree_runs pred nl demand impl pre post body rho' w after.
Proof.
 intros Agree[Actual Context]; split.
 - eapply(@borrowed_tree_runs_agree pre post impl); eassumption.
 - eapply observed_context_agree; eassumption.
Qed.
Lemma body_prefix_relation_map runs runs' rho guard initial count reached :
 (forall before after,runs rho before after ->runs' rho before after) ->body_prefix runs rho guard initial count reached ->
 body_prefix runs' rho guard initial count reached.
Proof. intros Included Prefix; induction Prefix; [constructor|eapply BP_step; eauto]. Qed.
Lemma borrowed_effect_prefix_relation_map runs runs' effects rho guard initial count reached events :
 (forall before after,runs rho before after ->runs' rho before after) ->
 borrowed_effect_prefix runs effects rho guard initial count reached events ->borrowed_effect_prefix runs' effects rho guard initial count reached events.
Proof. intros Included Prefix; induction Prefix; [constructor|eapply BEP_step; eauto]. Qed.
