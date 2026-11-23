From Coq Require Import List Arith Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS BranchCPS EvalModes
  PredicateConsume ProductionBinders HeapWellFormed MemoryFrame WriteCPS WriteBounds
  SourceExec PointResultReuse ContinuationReuse CheckpointCache.
Import ListNotations.
Set Implicit Arguments.

(* Composition for versioned fork7. Entries are actual semantic cuts and
   continuations, never a PID, hash or reconstructed JSON state. The native
   parser, source-prefix/meaning correspondence, OS COW/fd ownership and
   completeness of the recorded dependency context remain explicit interfaces.
   The residual body here is SourceExec.statement (assignment/sequence/if).
   Native calls, returns and larger program control require their existing
   program-level semantics and an additional current-prefix/cut correspondence;
   this module does not silently add those constructors to SourceExec. *)
Definition publish_edited_fork (store:checkpoint_store) parent child code body (accepted:bool) :=
  match store parent with
  | Some saved => if accepted then
      publish_checkpoint store child (replace_source_suffix saved code body) else store
  | None => store end.

Theorem edited_fork_keeps_parent store parent child saved code body :
  parent<>child -> store parent=Some saved ->
  publish_edited_fork store parent child code body true parent=Some saved.
Proof.
  intros Different Saved; unfold publish_edited_fork; rewrite Saved.
  eapply publishing_child_preserves_parent; eauto.
Qed.
Theorem edited_fork_publishes_current_cut store parent child saved code body :
  store parent=Some saved ->
  publish_edited_fork store parent child code body true child=
    Some (replace_source_suffix saved code body).
Proof. intro Saved; unfold publish_edited_fork; rewrite Saved; apply published_child_is_saved. Qed.
Theorem edited_fork_retains_actual_cut saved code body :
  cache_input (resume_context (replace_source_suffix saved code body))=cache_input (resume_context saved) /\
  cache_next (resume_context (replace_source_suffix saved code body))=cache_next (resume_context saved) /\
  cache_log (resume_context (replace_source_suffix saved code body))=cache_log (resume_context saved) /\
  resume_return (replace_source_suffix saved code body)=resume_return saved.
Proof. apply edited_suffix_keeps_cut. Qed.
Theorem edited_fork_executes_current_residual pred check upd saved code body :
  resume_source pred check upd (replace_source_suffix saved code body)=
  source_exec pred check upd code (cache_input (resume_context saved)) body
    (cache_next (resume_context saved)) (cache_log (resume_context saved)) (resume_return saved).
Proof. apply edited_suffix_executes_current_statement. Qed.
Theorem two_edited_children_keep_original store parent first second saved a b x y :
  parent<>first -> parent<>second -> store parent=Some saved ->
  publish_checkpoint
    (publish_checkpoint store first (replace_source_suffix saved a x))
    second (replace_source_suffix saved b y) parent=Some saved.
Proof.
  intros A B Saved; eapply publishing_child_preserves_parent; [exact B|].
  eapply publishing_child_preserves_parent; eauto.
Qed.
Theorem edited_child_survives_parent_eviction pred check upd store parent child saved code body :
  parent<>child -> store parent=Some saved ->
  exists retained,
    evict_checkpoint (publish_edited_fork store parent child code body true) parent child=Some retained /\
    resume_source pred check upd retained=
      resume_source pred check upd (replace_source_suffix saved code body).
Proof.
  intros Different Saved; eapply child_computation_survives_parent_eviction; [exact Different|].
  eapply edited_fork_publishes_current_cut; exact Saved.
Qed.
Theorem published_edit_keeps_prefix_debt pred check upd store parent child saved code body :
  store parent=Some saved ->
  (forall next,preserves_log (resume_return saved next)) ->
  forall retained vc,
    publish_edited_fork store parent child code body true child=Some retained ->
    In vc (cache_log (resume_context saved)) ->
    In vc (snd (resume_source pred check upd retained)).
Proof.
  intros Saved Keep retained vc Lookup Member.
  rewrite (@edited_fork_publishes_current_cut store parent child saved code body Saved) in Lookup.
  inversion Lookup; subst retained; eapply edited_suffix_keeps_prefix_vcs; eauto.
Qed.
Theorem published_edit_cannot_discharge_invalid_prefix pred nl check upd saved code body vc :
  (forall next,preserves_log (resume_return saved next)) ->
  In vc (cache_log (resume_context saved)) -> ~vc_valid pred nl vc ->
  ~log_valid pred nl (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. apply edited_suffix_does_not_discharge_old_invalid_vc. Qed.
Theorem distinct_actual_code_rejects_old_observation saved current :
  cache_code (resume_context saved)<>cache_code (resume_context current) ->
  source_continuation_dependencies saved<>source_continuation_dependencies current.
Proof.
  intros Different Equal; apply source_continuation_dependencies_complete in Equal.
  subst current; contradiction.
Qed.
Theorem distinct_actual_residual_rejects_old_observation saved current :
  cache_statement (resume_context saved)<>cache_statement (resume_context current) ->
  source_continuation_dependencies saved<>source_continuation_dependencies current.
Proof.
  intros Different Equal; apply source_continuation_dependencies_complete in Equal.
  subst current; contradiction.
Qed.
Theorem edited_child_memo_replays_current_computation pred check upd saved code body
    (memo:source_fragment_memo pred check upd) :
  source_continuation_dependencies (memo_request memo)=
    source_continuation_dependencies (replace_source_suffix saved code body) ->
  memo_answer memo=resume_source pred check upd (replace_source_suffix saved code body).
Proof. intro Match; symmetry; eapply fragment_memo_matching_computes; eauto. Qed.
Theorem edited_frontier_keeps_every_alternative_debt pred check upd frontier code body :
  (forall saved,In saved frontier -> forall next,preserves_log (resume_return saved next)) ->
  forall saved vc,In saved frontier -> In vc (cache_log (resume_context saved)) ->
  In vc (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. intros Keep saved vc Member Debt; eapply edited_suffix_keeps_prefix_vcs; eauto. Qed.
Theorem edited_fork_sound_with_current_cut_model pred nl rho check upd saved code body w final :
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input (resume_context saved)) w ->
  heap_wf (freeze (cache_input (resume_context saved))) ->
  bounded_state (cache_next (resume_context saved)) (cache_input (resume_context saved)) ->
  below (cache_next (resume_context saved)) (statement_vars body) ->
  (forall next,preserves_log (resume_return saved next)) ->
  resume_source pred check upd (replace_source_suffix saved code body)=(true,final) ->
  log_valid pred nl final ->
  execution_result pred nl rho w (cache_next (resume_context saved)) body (resume_return saved).
Proof. apply edited_suffix_sound. Qed.
Theorem rejected_edit_leaves_registry_unchanged store parent child code body key :
  publish_edited_fork store parent child code body false key=store key.
Proof. unfold publish_edited_fork; destruct (store parent); reflexivity. Qed.

Print Assumptions edited_fork_keeps_parent.
Print Assumptions edited_fork_publishes_current_cut.
Print Assumptions edited_fork_retains_actual_cut.
Print Assumptions edited_fork_executes_current_residual.
Print Assumptions two_edited_children_keep_original.
Print Assumptions edited_child_survives_parent_eviction.
Print Assumptions published_edit_keeps_prefix_debt.
Print Assumptions published_edit_cannot_discharge_invalid_prefix.
Print Assumptions distinct_actual_code_rejects_old_observation.
Print Assumptions distinct_actual_residual_rejects_old_observation.
Print Assumptions edited_child_memo_replays_current_computation.
Print Assumptions edited_frontier_keeps_every_alternative_debt.
Print Assumptions edited_fork_sound_with_current_cut_model.
Print Assumptions rejected_edit_leaves_registry_unchanged.
