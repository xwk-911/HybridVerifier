From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes
  PredicateConsume ProductionBinders HeapWellFormed MemoryFrame WriteCPS WriteBounds
  SourceExec PointResultReuse ContinuationReuse.
Import ListNotations.
Set Implicit Arguments.

(* A memoized fragment request contains its ACTUAL symbolic entry, fresh
   supply, ledger, source fragment and continuation. Names, PIDs, file hashes
   and native COW/CFG correspondence are not axiomatized as these values. *)
Record source_fragment_memo pred check upd := SourceFragmentMemo {
  memo_request : source_continuation;
  memo_answer : bool * list hybrid_vc;
  memo_computed : resume_source pred check upd memo_request = memo_answer
}.

Theorem fragment_memo_matching_computes pred check upd current
    (memo : source_fragment_memo pred check upd) :
  source_continuation_dependencies (memo_request memo) = source_continuation_dependencies current ->
  resume_source pred check upd current = memo_answer memo.
Proof.
  intro Match; apply source_continuation_dependencies_complete in Match.
  rewrite <- Match; apply memo_computed.
Qed.

Theorem fragment_memo_keeps_entry_vcs pred check upd current
    (memo : source_fragment_memo pred check upd) :
  source_continuation_dependencies (memo_request memo) = source_continuation_dependencies current ->
  (forall next, preserves_log (resume_return current next)) ->
  forall vc, In vc (cache_log (resume_context current)) -> In vc (snd (memo_answer memo)).
Proof.
  intros Match Keep vc Member.
  pose proof (@fragment_memo_matching_computes pred check upd current memo Match) as Computed.
  pose proof (@source_resume_keeps_log pred check upd current Keep vc Member) as Preserved.
  now rewrite Computed in Preserved.
Qed.

Theorem fragment_memo_still_requires_valid_vcs pred nl check upd
    (memo : source_fragment_memo pred check upd) vc :
  In vc (snd (memo_answer memo)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (memo_answer memo)).
Proof.
  intros Member Invalid Valid; apply Invalid.
  unfold log_valid in Valid; now apply Forall_forall with (x:=vc) in Valid.
Qed.

Theorem fragment_memo_sound pred nl rho check upd current
    (memo : source_fragment_memo pred check upd) w final :
  source_continuation_dependencies (memo_request memo) = source_continuation_dependencies current ->
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input (resume_context current)) w ->
  heap_wf (freeze (cache_input (resume_context current))) ->
  bounded_state (cache_next (resume_context current)) (cache_input (resume_context current)) ->
  below (cache_next (resume_context current)) (statement_vars (cache_statement (resume_context current))) ->
  (forall next, preserves_log (resume_return current next)) ->
  memo_answer memo = (true,final) -> log_valid pred nl final ->
  execution_result pred nl rho w (cache_next (resume_context current))
    (cache_statement (resume_context current)) (resume_return current).
Proof.
  intros Match Sound Local Update Scope Model Wf Bound Vars Keep Run Valid.
  pose proof (@fragment_memo_matching_computes pred check upd current memo Match) as Computed.
  rewrite Run in Computed; eapply source_resume_sound; eauto.
Qed.

(* This is the real source-CPS handoff, rather than reconstruction from a
   printed assertion. The continuation retains the rest of the computation. *)
Theorem fragment_checkpoint_source_handoff pred check upd code entry prefix suffix fresh ledger Q :
  source_exec pred check upd code entry (SSeq prefix suffix) fresh ledger Q =
  source_exec pred check upd code entry prefix fresh ledger
    (fun n state log => resume_source pred check upd
      (SourceContinuation (SourceCacheContext code suffix state n log) Q)).
Proof. apply source_sequence_handoff. Qed.

Definition checkpoint_store := nat -> option source_continuation.
Definition publish_checkpoint (store : checkpoint_store) id checkpoint : checkpoint_store :=
  fun key => if Nat.eq_dec key id then Some checkpoint else store key.
Definition evict_checkpoint (store : checkpoint_store) id : checkpoint_store :=
  fun key => if Nat.eq_dec key id then None else store key.

Theorem published_child_is_saved store id child :
  publish_checkpoint store id child id = Some child.
Proof. unfold publish_checkpoint; destruct (Nat.eq_dec id id); congruence. Qed.

Theorem publishing_child_preserves_parent store parent child_id parent_state child_state :
  parent<>child_id -> store parent=Some parent_state ->
  publish_checkpoint store child_id child_state parent=Some parent_state.
Proof. unfold publish_checkpoint; intros Different Saved; destruct (Nat.eq_dec parent child_id); congruence. Qed.

Theorem evicting_parent_preserves_saved_child store parent child child_state :
  parent<>child -> store child=Some child_state ->
  evict_checkpoint store parent child=Some child_state.
Proof. unfold evict_checkpoint; intros Different Saved; destruct (Nat.eq_dec child parent); congruence. Qed.

(* A saved child owns its full semantic continuation. Computing it does not
   depend on whether a registry still contains its original parent. *)
Theorem child_computation_survives_parent_eviction pred check upd store parent child saved :
  parent<>child -> store child=Some saved ->
  exists same, evict_checkpoint store parent child=Some same /\
    resume_source pred check upd same=resume_source pred check upd saved.
Proof.
  intros Different Saved; exists saved; split; [|reflexivity].
  eapply evicting_parent_preserves_saved_child; eauto.
Qed.

Theorem changed_entry_state_rejects_fragment memo_request current :
  cache_input (resume_context memo_request) <> cache_input (resume_context current) ->
  source_continuation_dependencies memo_request <> source_continuation_dependencies current.
Proof.
  intros Different Equal; apply source_continuation_dependencies_complete in Equal; subst; contradiction.
Qed.

Theorem changed_entry_fresh_rejects_fragment saved current :
  cache_next (resume_context saved) <> cache_next (resume_context current) ->
  source_continuation_dependencies saved <> source_continuation_dependencies current.
Proof.
  intros Different Equal; apply source_continuation_dependencies_complete in Equal; subst; contradiction.
Qed.

Theorem changed_entry_ledger_rejects_fragment saved current :
  cache_log (resume_context saved) <> cache_log (resume_context current) ->
  source_continuation_dependencies saved <> source_continuation_dependencies current.
Proof.
  intros Different Equal; apply source_continuation_dependencies_complete in Equal; subst; contradiction.
Qed.

Theorem complete_cached_frontier_replays_every_alternative pred check upd current memos :
  Forall2 (fun request memo => source_continuation_dependencies (memo_request memo) =
             source_continuation_dependencies request) current memos ->
  map (resume_source pred check upd) current =
  map (@memo_answer pred check upd) memos.
Proof.
  intro Matches; induction Matches; cbn; [reflexivity|].
  f_equal; [eapply fragment_memo_matching_computes; eauto|exact IHMatches].
Qed.

Print Assumptions fragment_memo_matching_computes.
Print Assumptions fragment_memo_keeps_entry_vcs.
Print Assumptions fragment_memo_still_requires_valid_vcs.
Print Assumptions fragment_memo_sound.
Print Assumptions fragment_checkpoint_source_handoff.
Print Assumptions published_child_is_saved.
Print Assumptions publishing_child_preserves_parent.
Print Assumptions evicting_parent_preserves_saved_child.
Print Assumptions child_computation_survives_parent_eviction.
Print Assumptions changed_entry_state_rejects_fragment.
Print Assumptions changed_entry_fresh_rejects_fragment.
Print Assumptions changed_entry_ledger_rejects_fragment.
Print Assumptions complete_cached_frontier_replays_every_alternative.
