From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume ResourceProduction
 ProductionBounds MemoryFrame WriteCPS WriteBounds FreshCall ProgramExec DeclarationCPS ScopeExitCPS.
From HybridQCP Require Import RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Theorem declaration_cps_restricted_sound pred nl rho upd code loc s small full x T n log Q final a after frame :
 predicates_local pred ->declaration_updater_sound pred nl upd ->declaration_updater_scoped upd ->
 frame_restricted_world frame small full ->models pred nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->
 (forall next,preserves_log(Q next)) ->
 declaration_cps upd code loc s x T n log Q=(true,final) ->log_valid pred nl final ->
 concrete_declare full x T a after ->
 exists small_after,concrete_declare small x T a small_after /\frame_restricted_world frame small_after after /\
 program_post pred nl rho n small_after Q.
Proof.
 intros Local Update Scoped Rel Model Wf Bound Keep Run Valid Actual.
 destruct(@restricted_declare_step frame small full x T a after Rel Actual)as[small_after[SmallRun Related]].
 exists small_after; split; [exact SmallRun|]. split; [exact Related|].
 eapply declaration_cps_sound; eassumption.
Qed.
Theorem scope_leave_cps_restricted_sound pred nl rho check upd code s small full event saved n log Q final after frame :
 symcheck_sound check ->predicates_local pred ->leave_updater_sound pred nl upd ->leave_updater_scoped upd ->
 frame_restricted_world frame small full ->models pred nl rho s small ->heap_wf(freeze s) ->bounded_state n s ->
 below n(term_vars(leave_address event)) ->below n(flat_map(fun xt=>term_vars(snd xt))(leave_bindings event)) ->
 env_matches rho(leave_bindings event)saved ->preserves_log Q ->
 scope_leave_cps pred check upd code s event log Q=(true,final) ->log_valid pred nl final ->
 concrete_leave full(denote rho(leave_address event))(leave_type event)saved after ->
 exists small_after out ll,frame_restricted_world frame small_after after /\
 concrete_leave small(denote rho(leave_address event))(leave_type event)saved small_after /\
 models pred nl rho out small_after /\heap_wf(freeze out) /\bounded_state n out /\
 Q out ll=(true,final) /\log_valid pred nl ll.
Proof.
 intros Sound Local Update Scoped Rel Model Wf Bound Address Bindings Env Keep Run Valid Actual.
 destruct(@scope_leave_cps_sound pred nl rho check upd code s small event saved n log Q final
 Sound Local Update Scoped Model Wf Bound Address Bindings Env Keep Run Valid)
 as(small_after & out & ll & SmallRun & NextModel & NextWf & NextBound & Next & NextValid).
 assert(wperm small(denote rho(leave_address event)))as Own by(inversion SmallRun; assumption).
 destruct(@restricted_leave_step frame small full(denote rho(leave_address event))(leave_type event)saved after Rel Own Actual)
 as[matched[Matched Related]].
 assert(small_after=matched)as Equal by(inversion SmallRun; inversion Matched; reflexivity); subst matched.
 exists small_after,out,ll; split; [exact Related|]. split; [exact SmallRun|]. split; [exact NextModel|].
 split; [exact NextWf|]. split; [exact NextBound|]. split; assumption.
Qed.
