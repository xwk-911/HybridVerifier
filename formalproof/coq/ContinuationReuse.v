From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
  BranchCPS PredicateConsume HeapWellFormed ProductionBinders MemoryFrame WriteCPS WriteBounds
  SourceExec PointResultReuse ProgramPrefixMachine CallPrefixSafety
  PartitionedSourcePrefixProgram DemandPrefix.
Import ListNotations.
Set Implicit Arguments.

(* A residual computation includes the actual continuation, not just displayed
   assertions. These are semantic values. Native COW/stack/serialization and
   dependency-completeness correspondence remain implementation obligations;
   no file hash or process identifier is assumed to denote this record. *)
Record source_continuation := SourceContinuation {
  resume_context : source_cache_context;
  resume_return : nat -> continuation
}.

Definition source_continuation_dependencies saved :=
  (source_cache_dependencies (resume_context saved), resume_return saved).
Definition resume_source pred check upd saved :=
  source_cache_compute pred check upd (resume_return saved) (resume_context saved).

Theorem source_continuation_dependencies_complete saved current :
  source_continuation_dependencies saved = source_continuation_dependencies current ->
  saved = current.
Proof.
  destruct saved as [s Q],current as [t R].
  unfold source_continuation_dependencies; cbn.
  intro Match.
  pose proof (f_equal fst Match) as Context.
  pose proof (f_equal snd Match) as Return.
  cbn in Context,Return.
  apply source_cache_dependencies_complete in Context; subst; reflexivity.
Qed.

Theorem matching_continuation_resumes_same_computation pred check upd saved current :
  source_continuation_dependencies saved = source_continuation_dependencies current ->
  resume_source pred check upd saved = resume_source pred check upd current.
Proof. intro Match; apply source_continuation_dependencies_complete in Match; now subst. Qed.

(* This is the actual SourceExec sequencing equation. A prefix hands its real
   state, fresh supply and ledger to the residual source computation. *)
Theorem source_sequence_handoff pred check upd code entry first rest next log Q :
  source_exec pred check upd code entry (SSeq first rest) next log Q =
  source_exec pred check upd code entry first next log
    (fun fresh state ledger => resume_source pred check upd
      (SourceContinuation (SourceCacheContext code rest state fresh ledger) Q)).
Proof. reflexivity. Qed.

Theorem source_resume_keeps_log pred check upd saved :
  (forall next, preserves_log (resume_return saved next)) ->
  forall vc, In vc (cache_log (resume_context saved)) ->
  In vc (snd (resume_source pred check upd saved)).
Proof.
  intros Keep vc Member; unfold resume_source,source_cache_compute.
  eapply source_exec_keeps_log; eauto.
Qed.

Theorem source_resume_sound pred nl rho check upd saved w final :
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input (resume_context saved)) w ->
  heap_wf (freeze (cache_input (resume_context saved))) ->
  bounded_state (cache_next (resume_context saved)) (cache_input (resume_context saved)) ->
  below (cache_next (resume_context saved)) (statement_vars (cache_statement (resume_context saved))) ->
  (forall next, preserves_log (resume_return saved next)) ->
  resume_source pred check upd saved = (true,final) -> log_valid pred nl final ->
  execution_result pred nl rho w (cache_next (resume_context saved))
    (cache_statement (resume_context saved)) (resume_return saved).
Proof.
  unfold resume_source,source_cache_compute; intros.
  eapply source_exec_sound; eauto.
Qed.

Theorem all_saved_alternatives_keep_vcs pred check upd alternatives :
  (forall saved, In saved alternatives -> forall next, preserves_log (resume_return saved next)) ->
  forall saved vc, In saved alternatives -> In vc (cache_log (resume_context saved)) ->
  In vc (snd (resume_source pred check upd saved)).
Proof. intros Keep saved vc Member VC; apply source_resume_keeps_log; eauto. Qed.

Theorem resume_does_not_discharge_invalid_entry_vc pred nl check upd saved vc :
  (forall next, preserves_log (resume_return saved next)) ->
  In vc (cache_log (resume_context saved)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (resume_source pred check upd saved)).
Proof.
  intros Keep Member Invalid Valid; apply Invalid.
  apply Forall_forall with (x:=vc) in Valid.
  - exact Valid.
  - eapply source_resume_keeps_log; eauto.
Qed.

(* The operational configuration contains the whole residual program and todo
   stack, including calls. Saving only a world or an observation is insufficient. *)
Theorem residual_program_safety M rho p w steps saved :
  program_prefix_safe M rho w p ->
  call_prefix (program_operational_machine M rho p) steps (PC_run p w []) saved ->
  call_machine_safe (program_operational_machine M rho p) saved.
Proof.
  intros Safe Prefix; eapply call_machine_safe_after_prefix; [|exact Prefix].
  apply program_prefix_safe_operational; exact Safe.
Qed.

Theorem residual_program_prefix_composes M rho p before cut after n m :
  call_prefix (program_operational_machine M rho p) n before cut ->
  call_prefix (program_operational_machine M rho p) m cut after ->
  call_prefix (program_operational_machine M rho p) (n+m) before after.
Proof. intros; eapply call_prefix_compose; eauto. Qed.

(* An old target's pruning decision cannot justify reuse for a new target.
   Context 2 can reach the new target 3 although the retained context 0 cannot.
   The native implementation therefore retires checkpoints after any prune. *)
Definition checkpoint_example_step (a b:nat) := (a=0 /\ b=1) \/ (a=2 /\ b=3).
Theorem pruned_checkpoint_loses_future_arrival :
  In 2 [0;2] /\ ~ In 2 [0] /\
  demand_path checkpoint_example_step 2 3 /\
  ~ demand_path checkpoint_example_step 0 3.
Proof.
  split; [cbn; auto|]. split; [cbn; lia|]. split.
  - econstructor; [unfold checkpoint_example_step; auto|constructor].
  - intro Run; inversion Run as [|s middle last Step Tail]; subst.
    destruct Step as [[A B]|[A B]]; [subst middle|lia].
    inversion Tail as [|s middle last Step2 Tail2]; subst.
    destruct Step2 as [[C D]|[C D]]; lia.
Qed.

(* Edited suffixes retain the REAL cut state, supply, ledger and return
   continuation. They run a new source statement under its new code identity.
   This does not identify the old and new residual computations. Native byte
   projection/frontier checks and preservation of the cut's interpretation
   must justify this semantic entry; JSON equality is not such a proof. *)
Definition replace_source_suffix saved code body :=
  SourceContinuation
    (SourceCacheContext code body (cache_input (resume_context saved))
      (cache_next (resume_context saved)) (cache_log (resume_context saved)))
    (resume_return saved).

Theorem edited_suffix_keeps_cut saved code body :
  cache_input (resume_context (replace_source_suffix saved code body)) =
    cache_input (resume_context saved) /\
  cache_next (resume_context (replace_source_suffix saved code body)) =
    cache_next (resume_context saved) /\
  cache_log (resume_context (replace_source_suffix saved code body)) =
    cache_log (resume_context saved) /\
  resume_return (replace_source_suffix saved code body) = resume_return saved.
Proof. repeat split; reflexivity. Qed.

Theorem edited_suffix_executes_current_statement pred check upd saved code body :
  resume_source pred check upd (replace_source_suffix saved code body) =
  source_exec pred check upd code (cache_input (resume_context saved)) body
    (cache_next (resume_context saved)) (cache_log (resume_context saved))
    (resume_return saved).
Proof. reflexivity. Qed.

Theorem edited_suffix_keeps_prefix_vcs pred check upd saved code body :
  (forall next, preserves_log (resume_return saved next)) ->
  forall vc, In vc (cache_log (resume_context saved)) ->
  In vc (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. intros Keep vc Member; eapply source_resume_keeps_log; eauto. Qed.

Theorem edited_suffix_does_not_discharge_old_invalid_vc pred nl check upd saved code body vc :
  (forall next, preserves_log (resume_return saved next)) ->
  In vc (cache_log (resume_context saved)) -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (resume_source pred check upd (replace_source_suffix saved code body))).
Proof. intros; eapply resume_does_not_discharge_invalid_entry_vc; eauto. Qed.

(* Crucially the MODEL premise is under the current predicate/NL meanings.
   An old versioned pending certificate does not establish that premise. *)
Theorem edited_suffix_sound pred nl rho check upd saved code body w final :
  symcheck_sound check -> predicates_local pred ->
  write_updater_sound pred nl upd -> write_updater_scoped upd ->
  models pred nl rho (cache_input (resume_context saved)) w ->
  heap_wf (freeze (cache_input (resume_context saved))) ->
  bounded_state (cache_next (resume_context saved)) (cache_input (resume_context saved)) ->
  below (cache_next (resume_context saved)) (statement_vars body) ->
  (forall next, preserves_log (resume_return saved next)) ->
  resume_source pred check upd (replace_source_suffix saved code body) = (true,final) ->
  log_valid pred nl final ->
  execution_result pred nl rho w (cache_next (resume_context saved)) body (resume_return saved).
Proof.
  unfold replace_source_suffix, resume_source, source_cache_compute; cbn.
  intros; eapply source_exec_sound; eauto.
Qed.

(* Concrete prefix execution is reusable for a changed suffix only at a
   real cut of the current program. This relation contains neither cache
   status strings nor proof upgrades. *)
Theorem edited_suffix_concrete_composes rho entry cut final prefix suffix :
  source_runs rho entry prefix cut -> source_runs rho cut suffix final ->
  source_runs rho entry (SSeq prefix suffix) final.
Proof. intros; econstructor; eauto. Qed.

Print Assumptions source_continuation_dependencies_complete.
Print Assumptions matching_continuation_resumes_same_computation.
Print Assumptions source_sequence_handoff.
Print Assumptions source_resume_keeps_log.
Print Assumptions source_resume_sound.
Print Assumptions all_saved_alternatives_keep_vcs.
Print Assumptions resume_does_not_discharge_invalid_entry_vc.
Print Assumptions residual_program_safety.
Print Assumptions residual_program_prefix_composes.
Print Assumptions pruned_checkpoint_loses_future_arrival.
Print Assumptions edited_suffix_keeps_cut.
Print Assumptions edited_suffix_executes_current_statement.
Print Assumptions edited_suffix_keeps_prefix_vcs.
Print Assumptions edited_suffix_does_not_discharge_old_invalid_vc.
Print Assumptions edited_suffix_sound.
Print Assumptions edited_suffix_concrete_composes.
