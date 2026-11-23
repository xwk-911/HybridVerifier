From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
 ProductionBinders ProductionBounds MemoryFrame DeclarationCPS ScopeExitCPS CallBounds ProduceCPS.
From HybridQCP Require Import ParameterCleanup.
Import ListNotations.
Set Implicit Arguments.
Definition restore_caller_state s bindings :=with_eta(with_gamma s bindings)[].
Definition cleanup_slot_values rho(slots:list(term*nat)) :=map(fun slot=>(denote rho(fst slot),snd slot))slots.
Definition cleanup_slot_vars(slots:list(term*nat)) :=flat_map(fun slot=>term_vars(fst slot))slots.
Fixpoint cleanup_parameters_cps pred check upd code loc bindings slots s log(Q:continuation) :=match slots with
 |[]=>Q(restore_caller_state s bindings)log
 |(address,T)::rest=>leave_one_cps pred check upd code s(LeaveEvent loc address T bindings)log
   (fun out ll=>cleanup_parameters_cps pred check upd code loc bindings rest out ll Q)end.
Lemma cleanup_parameters_keeps pred check upd code loc bindings slots :forall s log Q,preserves_log Q ->forall v,In v log ->
 In v(snd(cleanup_parameters_cps pred check upd code loc bindings slots s log Q)).
Proof.
 induction slots as[|[address T]rest IH]; intros s log Q Keep v Member; cbn[cleanup_parameters_cps].
 - apply Keep,Member.
 - exact(@leave_one_keeps_log pred check upd code s(LeaveEvent loc address T bindings)log
   (fun out ll=>cleanup_parameters_cps pred check upd code loc bindings rest out ll Q)
   (fun out ll u InLog=>IH out ll Q Keep u InLog)v Member).
Qed.
Lemma restore_caller_models pred nl rho s w bindings saved :models pred nl rho s w ->env_matches rho bindings saved ->
 models pred nl rho(restore_caller_state s bindings)(restore_caller_environment w saved).
Proof.
 intros[Heap[Opt[Env[Path NL]]]]Saved; split; [exact Heap|]. split; [exact Opt|].
 split; [exact Saved|]. split; [exact Path|constructor].
Qed.
Theorem cleanup_parameters_cps_sound pred nl rho check upd code loc bindings slots :forall s w saved n log Q final,
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 preserves_log Q ->cleanup_parameters_cps pred check upd code loc bindings slots s log Q=(true,final) ->log_valid pred nl final ->
 exists after out ll,parameters_cleanup w(cleanup_slot_values rho slots)saved after /\models pred nl rho out after /\
 heap_wf(freeze out) /\bounded_state n out /\Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
 induction slots as[|[address T]rest IH]; intros s w saved n log Q final Sound Local Update Scoped Model Wf Bound Slots Bindings Env Keep Run Valid.
 - exists(restore_caller_environment w saved),(restore_caller_state s bindings),log.
   split; [constructor|]. split; [apply restore_caller_models; assumption|].
   split; [exact Wf|]. split; [apply empty_eta_bounded,with_gamma_bounded; assumption|].
   split; [exact Run|]. eapply continuation_input_valid; [exact Keep|exact Run|exact Valid].
 - change(below n(term_vars address++cleanup_slot_vars rest))in Slots; apply below_app in Slots as[Address Rest].
   destruct(@leave_one_cps_sound pred nl rho check upd code s w(LeaveEvent loc address T bindings)saved n log
   (fun out ll=>cleanup_parameters_cps pred check upd code loc bindings rest out ll Q)final
   Sound Local Update Scoped Model Wf Bound Address Bindings Env
   ltac:(intros out ll v Member; apply cleanup_parameters_keeps; assumption)Run Valid)
   as(middle & out & ll & Leave & Model1 & Wf1 & Bound1 & Next & Vl).
   destruct(IH out middle saved n ll Q final Sound Local Update Scoped Model1 Wf1 Bound1 Rest Bindings Env Keep Next Valid)
   as(after & finalstate & lastlog & Cleanup & Model2 & Wf2 & Bound2 & Done & LastValid).
   exists after,finalstate,lastlog; split; [econstructor; [exact Leave|exact Cleanup]|].
   split; [exact Model2|]. split; [exact Wf2|]. split; [exact Bound2|]. split; assumption.
Qed.
Theorem cleanup_parameters_checks_liveness pred nl rho check upd code loc bindings slots s w saved n log Q final :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 models pred nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->
 below n(cleanup_slot_vars slots) ->below n(flat_map(fun xt=>term_vars(snd xt))bindings) ->env_matches rho bindings saved ->
 preserves_log Q ->cleanup_parameters_cps pred check upd code loc bindings slots s log Q=(true,final) ->log_valid pred nl final ->
 Forall(parameter_slot_live w)(cleanup_slot_values rho slots).
Proof.
 intros Sound Local Update Scoped Model Wf Bound Slots Bindings Env Keep Run Valid.
 destruct(@cleanup_parameters_cps_sound pred nl rho check upd code loc bindings slots s w saved n log Q final
 Sound Local Update Scoped Model Wf Bound Slots Bindings Env Keep Run Valid)as(after & out & ll & Cleanup & Rest).
 exact(parameters_cleanup_requires_live Cleanup).
Qed.
