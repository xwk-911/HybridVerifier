From Coq Require Import List Arith.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS PredicateConsume
 Consolidate StorageConsume ConsumeStorageCPS ResourceProduction MemoryFrame WriteCPS.
From HybridQCP Require Import RestrictedWorldSteps.
Import ListNotations.
Set Implicit Arguments.
Theorem write_cps_restricted_sound pred nl rho check upd code before s small full event after log Q final frame :
 symcheck_sound check ->predicates_local pred ->write_updater_sound pred nl upd ->
 frame_restricted_world frame small full ->
 models pred nl rho before small ->models pred nl rho s small ->heap_wf(freeze s) ->preserves_log Q ->
 write_cps pred check upd code before s event log Q=(true,final) ->log_valid pred nl final ->
 concrete_write full(denote rho(write_address event))(write_type event)(denote rho(write_value event))after ->
 exists out small_after local_log,
 frame_restricted_world frame small_after after /\
 concrete_write small(denote rho(write_address event))(write_type event)(denote rho(write_value event))small_after /\
 models pred nl rho out small_after /\heap_wf(freeze out) /\
 In(Storage(Cell(write_address event)(write_type event)(Some(write_value event))))(h(freeze out)) /\
 Q out local_log=(true,final) /\log_valid pred nl local_log.
Proof.
 intros Sound Local Update Rel Before Model Wf Keep Run Valid Actual.
 destruct(@write_cps_sound pred nl rho check upd code before s small event log Q final
 Sound Local Update Before Model Wf Keep Run Valid)
 as(out & small_after & local_log & SmallWrite & NextModel & NextWf & Cell & Next & NextValid).
 assert(wperm small(denote rho(write_address event)))as Own by(inversion SmallWrite; assumption).
 destruct(@restricted_write_step frame small full(denote rho(write_address event))(write_type event)(denote rho(write_value event))after Rel Own Actual)
 as[matched[Matched MatchRel]].
 assert(small_after=matched)as Equal by(inversion SmallWrite; inversion Matched; reflexivity); subst matched.
 exists out,small_after,local_log; split; [exact MatchRel|]. split; [exact SmallWrite|]. split; [exact NextModel|].
 split; [exact NextWf|]. split; [exact Cell|]. split; assumption.
Qed.
