From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume ResourceFilter QuantifiedSupport ProductionBinders MemoryFrame WriteCPS AssignmentCPS ReturnCall ProgramExec SourceCall
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry LoopPrefixes Havoc HavocExit LoopAfter
  LocalFrame HybridEffects HybridHavoc HybridLoopEffects SourceLoop FramedLoopPrefixes TracedLoopExit
  SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples
  FramedLoopExamples SourceLoopExamples.
Import ListNotations.
Definition retaining_loop := exec_source_loop no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9(fun _=>true)(fun _=>true)(fun _=>true)choose_atom
  hybrid_caller_state local_invariant local_guard local_body 0[]after_cont.
Definition retaining_log := [tail_vc;tail_vc]++local_entry_log++computed_log.
Example retaining_actual_log : retaining_loop=(true,retaining_log).
Proof. vm_compute; reflexivity. Qed.
Lemma retaining_log_valid : log_valid no_pred parameter_nl retaining_log.
Proof.
  constructor; [exact tail_vc_valid|]. constructor; [exact tail_vc_valid|].
  apply Forall_app; split; [exact local_entry_log_valid|exact local_log_valid].
Qed.
Definition retained_residual := State(freeze hybrid_caller_state)local_entry_log.
Example actual_retained_entry log(Q:nat->continuation) :
  consume_loop_entry no_pred parameter_nl(fun _ _=>false)no_solver(fun _=>true)choose_atom
    hybrid_caller_state local_invariant local_guard 0 log Q=Q 1 retained_residual(local_entry_log++log).
Proof. reflexivity. Qed.
Example actual_retained_exit :
  reconstruct_loop_exit no_solver(fun _=>true)retained_residual local_invariant local_guard 1
    (local_entry_log++computed_log)after_cont=(true,retaining_log).
Proof. vm_compute; reflexivity. Qed.
Lemma retained_residual_model : symbolic_models no_pred(fun _=>0)(freeze retained_residual)
  (transfer caller_world(fun _=>False)).
Proof.
  destruct hybrid_caller_model as[Heap[Opt[Env[Path NL]]]]; split.
  - destruct Heap as[p[Sub H]]; exists p; split; [intros a Own; split; [exact(Sub a Own)|tauto]|exact H].
  - split; [constructor|]. split; assumption.
Qed.
Lemma after_cont_keeps next : preserves_log(after_cont next).
Proof. intros s log v Member; apply exec_hybrid_program_keeps_log; [intro n; exact pass_arm_preserves|exact Member]. Qed.

(* No semantic frame obligation is postulated for this instance: writes-only
   syntax supplies retained storage's scope; its cache is empty; and emp
   gives the invariant an empty footprint. *)
Lemma retained_exit_scope count after events :
  hybrid_effect_prefix no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
    local_guard local_body count caller_world after events ->
  exit_effect_scope no_pred parameter_nl(fun _=>0)(fun _=>0)no_solver(fun _=>true)retained_residual
    local_invariant caller_world after events.
Proof.
  intro Effects; split.
  - apply selected_storage_write_scope.
    + eapply writes_only_prefix_effects with(body:=local_body); [reflexivity|exact Effects].
    + intros r [Eq|F]; [subst r; eexists; split; reflexivity|contradiction].
  - split.
    + intros r F; contradiction.
    + intros pc po [NL Emp] Heap a C O; exact(Emp a C).
Qed.
Theorem every_local_exit_reaches_the_actual_continuation count after :
  while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
  cevaluates(fun _=>0)after local_guard 0 ->
  program_post no_pred parameter_nl(fun _=>0)0 after after_cont.
Proof.
  intros Prefix Guard.
  destruct(proj2 complete_local_loop_prefixes count after Prefix)as[[pc[Sub Inv]][events Effects]].
  destruct(hybrid_prefix_preserves Effects)as[Frame Storage].
  destruct(retained_exit_scope count after events Effects)as[Scope[Cache Separate]].
  apply(@program_post_weaken no_pred parameter_nl(fun _=>0)(fun _=>0)0 1 after after_cont
    ltac:(intros z H; reflexivity)ltac:(lia)).
  eapply(@reconstruct_exit_from_effects no_pred parameter_nl(fun _=>0)no_solver(fun _=>true)
    retained_residual local_invariant local_guard 1 caller_world(fun _=>False)after events pc
    (local_entry_log++computed_log)after_cont retaining_log).
  - intros id args; apply emp_local.
  - exact no_solver_sound.
  - exact retained_residual_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact Frame.
  - exact Storage.
  - exact Scope.
  - exact Cache.
  - exact Inv.
  - exact Sub.
  - intros po Heap; exact(Separate pc po Inv Heap).
  - exact Guard.
  - exact after_cont_keeps.
  - exact actual_retained_exit.
  - exact retaining_log_valid.
Qed.

Theorem every_retaining_loop_exit_has_a_safe_tail count after :
  while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
  cevaluates(fun _=>0)after local_guard 0 ->
  program_result no_pred parameter_nl hybrid_bit_impl(fun _=>0)after 0 tail_program(fun _=>pass_arm).
Proof.
  intros Prefix Guard.
  destruct(every_local_exit_reaches_the_actual_continuation count after Prefix Guard)
    as[rho1[next[out[ll[lf[Agree[Le[Model[Wf[Bound[Run[Vl Vf]]]]]]]]]]]].
  apply(@hybrid_result_rebase hybrid_bit_specs no_pred parameter_nl hybrid_bit_impl(fun _=>0)rho1 after 0 next
    tail_program(fun _=>pass_arm)Agree Le ltac:(intros x H; contradiction)).
  eapply(@exec_hybrid_program_sound tail_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater hybrid_bit_specs 0 out after rho1 next ll(fun _=>pass_arm)lf).
  - exact hybrid_bit_interfaces.
  - exact Model.
  - exact Wf.
  - exact Bound.
  - intros x H; contradiction.
  - intro ns; exact pass_arm_preserves.
  - exact Run.
  - exact Vf.
Qed.
Theorem retaining_loop_tail_writes_42 count after final :
  while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
  program_runs hybrid_bit_impl(fun _=>0)after tail_program final -> wmem final 1=Some(0,Some 42).
Proof.
  intros Prefix Run.
  destruct(proj2 complete_local_loop_prefixes count after Prefix)as[Inv[events Effects]].
  pose proof(traced_environment(proj1(hybrid_prefix_preserves Effects)))as Env.
  inversion Run; subst; match goal with H:assignment_executes _ _ _ _ _ _ |- _ => destruct H as[a[v[Addr[Val Write]]]] end.
  inversion Addr; subst.
  assert(a=1)as Eq.
  { match goal with H:wenv after 3=Some a |- _ => rewrite Env in H; inversion H; reflexivity end. }
  subst a.
  inversion Val; subst; match goal with H:evaluates _ _ (EValue(Lit 42)) _ |- _ => inversion H; subst end.
  inversion Write; subst; reflexivity.
Qed.
Example complete_retaining_vc_count : length retaining_log=13.
Proof. reflexivity. Qed.

Definition unrepresented_residual := State(Snapshot true[][][][(3,Lit 1)][])[].
Lemma unrepresented_residual_model : symbolic_models no_pred(fun _=>0)(freeze unrepresented_residual)
  (transfer caller_world(fun _=>False)).
Proof.
  split; [exists(fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [constructor; [reflexivity|constructor]|constructor].
Qed.
Example broad_memory_frame_is_unnecessary : ~havoc_frame(fun _=>0)[]caller_world local_after.
Proof.
  intro Frame.
  destruct(@havoc_away _ _ _ _ Frame 1 ltac:(reflexivity)ltac:(intros t H; contradiction))as[Own Equal].
  discriminate.
Qed.
Example empty_cache_still_has_a_sound_exit_model :
  models no_pred parameter_nl(fun _=>0)(havoc_exit_base no_solver(fun _=>true)unrepresented_residual)local_after.
Proof.
  eapply(@traced_exit_base no_pred parameter_nl(fun _=>0)no_solver(fun _=>true)unrepresented_residual
    caller_world(fun _=>False)local_after[Wrote 1]).
  - intros id args; apply emp_local.
  - exact unrepresented_residual_model.
  - apply traced_write_frame with(T:=0)(v:=0); econstructor; [reflexivity|discriminate|reflexivity].
  - intros r H; contradiction.
Qed.
