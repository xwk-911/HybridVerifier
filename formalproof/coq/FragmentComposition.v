From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory SymbolicState ReadCPS Expressions EvalModes BranchCPS
  PredicateConsume HeapWellFormed ProductionBinders MemoryFrame WriteCPS
  WriteBounds AssignmentCPS SourceExec NoUpdaterProjection ConditionalEval HybridEffects
  DelayedFrameRetention ScopeExitCPS LexicalStack.
Import ListNotations.
Set Implicit Arguments.

(* The implementation admits only symbolic steps which do not need deferred
   NL. It executes their C semantics in order, with empty live NL after each
   store. At the boundary a single oracle updates the ORIGINAL valid entry.
   This is a data-oracle interface, analogous to write_updater_sound; it does
   not assume safety or correctness of a fragment scheduler. *)
Definition fragment_updater := state -> statement -> state -> list nl_atom.
Definition update_fragment (upd : fragment_updater) entry stmt after :=
  with_eta after (upd entry stmt after).
Definition fragment_updater_sound pred nl (upd : fragment_updater) :=
  forall rho initial next entry stmt after w w',
    models pred nl rho entry w -> agrees_below initial rho next ->
    source_runs rho w stmt w' -> symbolic_models pred next (freeze after) w' ->
    Forall (fun atom => nl_holds nl next atom w') (upd entry stmt after).
Definition fragment_updater_scoped (upd : fragment_updater) :=
  forall entry stmt after n, bounded_state n after ->
    below n (flat_map (fun atom => terms_vars (nl_args atom)) (upd entry stmt after)).

Definition fragment_exec pred check upd code entry stmt n log (Q : nat -> continuation) :=
  source_exec pred check empty_write_updater code entry stmt n log
    (fun next after emitted => Q next (update_fragment upd entry stmt after) emitted).

Lemma fragment_update_bounded upd entry stmt after n :
  fragment_updater_scoped upd -> bounded_state n after ->
  bounded_state n (update_fragment upd entry stmt after).
Proof.
  intros Scoped Bound; pose proof (Scoped entry stmt after n Bound) as New.
  destruct after as [[b ns hs os gs ps] vs].
  unfold bounded_state,snapshot_vars,update_fragment,with_eta in *; cbn in *.
  intros x Member; repeat rewrite in_app_iff in Member.
  unfold below in Bound; repeat setoid_rewrite in_app_iff in Bound; firstorder.
Qed.

Theorem fragment_update_preserves_components upd entry stmt after :
  isHybrid (freeze (update_fragment upd entry stmt after)) = isHybrid (freeze after) /\
  h (freeze (update_fragment upd entry stmt after)) = h (freeze after) /\
  hopt (freeze (update_fragment upd entry stmt after)) = hopt (freeze after) /\
  gamma (freeze (update_fragment upd entry stmt after)) = gamma (freeze after) /\
  pi (freeze (update_fragment upd entry stmt after)) = pi (freeze after) /\
  vcs (update_fragment upd entry stmt after) = vcs after.
Proof. repeat split; reflexivity. Qed.

Theorem fragment_exec_keeps_log stmt pred check upd code entry n log Q :
  (forall next, preserves_log (Q next)) -> forall vc, In vc log ->
  In vc (snd (fragment_exec pred check upd code entry stmt n log Q)).
Proof.
  intros Keep vc Member; unfold fragment_exec.
  apply source_exec_keeps_log; [|exact Member].
  intros next after emitted goal Has; apply Keep; exact Has.
Qed.

(* The core symbolic safety and source execution come from source_exec_sound,
   including its frozen VC log. The final oracle only supplies NL. *)
Theorem source_fragment_sound stmt : forall pred nl rho check upd code entry w n log Q final,
  symcheck_sound check -> predicates_local pred ->
  fragment_updater_sound pred nl upd -> fragment_updater_scoped upd ->
  models pred nl rho entry w -> heap_wf (freeze entry) ->
  bounded_state n entry -> below n (statement_vars stmt) ->
  (forall next, preserves_log (Q next)) ->
  fragment_exec pred check upd code entry stmt n log Q = (true,final) ->
  log_valid pred nl final -> execution_result pred nl rho w n stmt Q.
Proof.
  intros pred nl rho check upd code entry w n log Q final
    Sound Local Update Scoped Model Wf Bound Vars Keep Run Valid.
  unfold fragment_exec in Run.
  assert (forall next, preserves_log
    (fun after emitted => Q next (update_fragment upd entry stmt after) emitted)) as KeepEnd.
  { intros next after emitted vc Member; apply Keep; exact Member. }
  destruct (@source_exec_sound stmt pred nl rho check empty_write_updater code
    entry w n log _ final Sound Local (@empty_write_updater_sound pred nl)
    empty_write_updater_scoped Model Wf Bound Vars KeepEnd Run Valid)
    as (rho' & next & after & w' & emitted & done & Agree & Le & Runs &
        After & WellFormed & Bounded & End & EmittedValid & DoneValid).
  assert (symbolic_models pred rho' (freeze after) w') as Symbolic.
  { unfold models,snapshot_models in After; unfold symbolic_models; tauto. }
  assert (models pred nl rho' (update_fragment upd entry stmt after) w') as Updated.
  { apply reattach_updated_nl; [exact Symbolic|]. eapply Update; eauto. }
  eapply (@pack_execution pred nl rho rho' w n stmt Q next
    (update_fragment upd entry stmt after) w' emitted done); try eassumption.
  apply fragment_update_bounded; assumption.
Qed.

Theorem deferred_write_has_no_live_nl code before event after :
  eta (freeze (update_write empty_write_updater code before event after)) = [].
Proof. reflexivity. Qed.

Theorem entry_nl_cannot_be_used_in_middle pred nl rho entry middle w :
  (exists atom, In atom (eta (freeze entry)) /\ ~ nl_holds nl rho atom w) ->
  ~ models pred nl rho (with_eta middle (eta (freeze entry))) w.
Proof. apply stale_nl_is_not_restorable. Qed.

Definition empty_fragment_updater : fragment_updater := fun _ _ _ => [].
Theorem empty_fragment_updater_sound pred nl :
  fragment_updater_sound pred nl empty_fragment_updater.
Proof. intros rho initial next entry stmt after w w' Model Agree Runs Symbolic; constructor. Qed.
Theorem empty_fragment_updater_scoped : fragment_updater_scoped empty_fragment_updater.
Proof. intros entry stmt after n Bound x Member; inversion Member. Qed.

(* Actual source execution determines the effect trace. This relation does not
   assume a scheduler or a symbolic permission check is correct. *)
Inductive source_fragment_effects (rho : valuation) :
    world -> statement -> world -> list memory_event -> Prop :=
  | FE_skip w : source_fragment_effects rho w SSkip w []
  | FE_assign w w' loc l e T a v :
      addresses rho w l a -> cevaluates rho w e v -> concrete_write w a T v w' ->
      source_fragment_effects rho w (SAssign loc l e T) w' [Wrote a]
  | FE_seq w middle w' a b ea eb :
      source_fragment_effects rho w a middle ea ->
      source_fragment_effects rho middle b w' eb ->
      source_fragment_effects rho w (SSeq a b) w' (ea ++ eb)
  | FE_if_true w w' g a b v events : cevaluates rho w g v -> v <> 0 ->
      source_fragment_effects rho w a w' events ->
      source_fragment_effects rho w (SIf g a b) w' events
  | FE_if_false w w' g a b events : cevaluates rho w g 0 ->
      source_fragment_effects rho w b w' events ->
      source_fragment_effects rho w (SIf g a b) w' events.

Theorem source_fragment_effects_actual rho w stmt w' events :
  source_fragment_effects rho w stmt w' events -> source_runs rho w stmt w'.
Proof.
  intro Run; induction Run; try (econstructor; eauto; fail).
  apply Run_assign; exists a,v; auto.
Qed.

Theorem actual_source_fragment_has_effects rho w stmt w' :
  source_runs rho w stmt w' ->
  exists events, source_fragment_effects rho w stmt w' events.
Proof.
  intro Run; induction Run.
  - exists []; constructor.
  - destruct H as [a [v [Addr [Eval Write]]]]; exists [Wrote a]; econstructor; eauto.
  - destruct IHRun1 as [ea A]; destruct IHRun2 as [eb B].
    exists (ea ++ eb); econstructor; eauto.
  - destruct IHRun as [events E]; exists events; eapply FE_if_true; eauto.
  - destruct IHRun as [events E]; exists events; eapply FE_if_false; eauto.
Qed.

Theorem source_fragment_effects_frame rho w stmt w' events :
  source_fragment_effects rho w stmt w' events -> traced_frame events w w'.
Proof.
  intro Run; induction Run.
  - apply traced_frame_refl.
  - eapply traced_write_frame; eauto.
  - eapply traced_frame_trans; eauto.
  - exact IHRun.
  - exact IHRun.
Qed.

(* Native effect summaries may coalesce identical footprints. All effects
   must remain represented; removing a distinct write is not permitted. *)
Definition same_effects (actual recorded : list memory_event) :=
  forall event, In event actual <-> In event recorded.

Theorem same_effects_preserve actual recorded a :
  same_effects actual recorded ->
  (events_preserve actual a <-> events_preserve recorded a).
Proof.
  intro Same; unfold events_preserve; repeat rewrite Forall_forall.
  split; intros Preserve event Member; apply Preserve; apply Same; exact Member.
Qed.

Theorem retention_witness_same_effects origin pred rho r actual recorded retained before :
  same_effects actual recorded ->
  (retention_goal origin pred rho r actual retained before <->
   retention_goal origin pred rho r recorded retained before).
Proof.
  intro Same.
  assert (forall p : permission,
    (forall a, p a -> events_preserve actual a) <->
    (forall a, p a -> events_preserve recorded a)) as AwayEquivalent.
  { intro p; split; intros Away a Own.
    - apply (proj1 (same_effects_preserve a Same)),Away,Own.
    - apply (proj2 (same_effects_preserve a Same)),Away,Own. }
  destruct origin; unfold retention_goal,owned_retention_witness,retention_witness;
    setoid_rewrite AwayEquivalent; reflexivity.
Qed.

(* The NL oracle sees the original valid entry and final symbolic state.
   Retention uses that same entry's PRE and ALL effects, independently of
   newly generated NL. The resulting resource is conditional on its VC. *)
Theorem source_fragment_boundary_retention_sound pred nl rho upd entry stmt after
    before final events recorded loc origin r :
  predicates_local pred -> fragment_updater_sound pred nl upd ->
  models pred nl rho entry before ->
  source_fragment_effects rho before stmt final events -> same_effects events recorded ->
  symbolic_models pred rho (freeze after) final ->
  vc_valid pred nl (retention_vc loc (freeze entry) origin pred r recorded (h (freeze after))) ->
  models pred nl rho (restore_retained origin r (update_fragment upd entry stmt after)) final.
Proof.
  intros Local Update Original Effects Same Symbolic Valid.
  assert (Forall (fun atom => nl_holds nl rho atom final) (upd entry stmt after)) as NewNL.
  { eapply Update with (initial:=0) (next:=rho); eauto using source_fragment_effects_actual.
    intros x Impossible; lia. }
  assert (vc_valid pred nl
    (retention_vc loc (freeze entry) origin pred r events (h (freeze after)))) as ActualVC.
  { intros next w Model; apply (proj2 (@retention_witness_same_effects origin pred next r
      events recorded (h (freeze after)) w Same)); apply Valid; exact Model. }
  assert (symbolic_models pred rho (freeze (restore_retained origin r after)) final) as Restored.
  { eapply frozen_retention_vc_sound; eauto using source_fragment_effects_frame. }
  replace (restore_retained origin r (update_fragment upd entry stmt after)) with
    (with_eta (restore_retained origin r after) (upd entry stmt after)) by
    (destruct origin; reflexivity).
  apply reattach_updated_nl; assumption.
Qed.

Theorem retention_boundary_ignores_end_nl loc entry origin pred r events after ns :
  retention_vc loc (freeze entry) origin pred r events (h (freeze (with_eta after ns))) =
  retention_vc loc (freeze entry) origin pred r events (h (freeze after)).
Proof. reflexivity. Qed.

(* A real scope boundary still flushes an open fragment first. When the whole
   exited stack has NO lifetime events, cleanup is the existing LexicalStack
   identity, not an invocation of an NL/leave oracle. Arbitrary NL predicates
   are preserved because the concrete world is the SAME world. *)
Theorem empty_scope_unwind_uses_no_leave_oracle pred check first second code s log Q :
  leave_stack_cps pred check first code s [] log Q =
  leave_stack_cps pred check second code s [] log Q.
Proof. reflexivity. Qed.

Theorem empty_scope_unwind_keeps_exact_computation pred check upd code s log Q :
  leave_stack_cps pred check upd code s [] log Q = Q s log.
Proof. reflexivity. Qed.

Theorem empty_scope_concrete_world_is_identical w after :
  concrete_leave_stack w [] after -> after = w.
Proof. intro Run; inversion Run; reflexivity. Qed.

Theorem empty_scope_preserves_arbitrary_current_nl pred nl rho s w after :
  concrete_leave_stack w [] after -> models pred nl rho s w -> models pred nl rho s after.
Proof.
  intros Run Model; pose proof (empty_scope_concrete_world_is_identical Run) as Same.
  now rewrite Same.
Qed.

Lemma concat_empty_scope_events (scopes : list (list leave_event)) :
  Forall (fun events => events = []) scopes -> concat scopes = [].
Proof. intro Empty; induction Empty; cbn; [reflexivity|now rewrite H, IHEmpty]. Qed.

Theorem multiple_empty_scopes_keep_state_and_log pred check upd code s log Q scopes :
  Forall (fun events => events = []) scopes ->
  leave_stack_cps pred check upd code s (concat scopes) log Q = Q s log.
Proof. intro Empty; rewrite (concat_empty_scope_events Empty); reflexivity. Qed.

(* Native admission, AST/trace correspondence, version and allocation/lifetime
   evidence still require implementation correspondence. These theorems do
   not authorize old live NL, missing effects, or reads from pending. *)
Print Assumptions source_fragment_sound.
Print Assumptions fragment_exec_keeps_log.
Print Assumptions fragment_update_preserves_components.
Print Assumptions deferred_write_has_no_live_nl.
Print Assumptions entry_nl_cannot_be_used_in_middle.
Print Assumptions empty_fragment_updater_sound.
Print Assumptions empty_fragment_updater_scoped.
Print Assumptions source_fragment_effects_actual.
Print Assumptions actual_source_fragment_has_effects.
Print Assumptions source_fragment_effects_frame.
Print Assumptions same_effects_preserve.
Print Assumptions retention_witness_same_effects.
Print Assumptions source_fragment_boundary_retention_sound.
Print Assumptions retention_boundary_ignores_end_nl.
Print Assumptions empty_scope_unwind_uses_no_leave_oracle.
Print Assumptions empty_scope_unwind_keeps_exact_computation.
Print Assumptions empty_scope_concrete_world_is_identical.
Print Assumptions empty_scope_preserves_arbitrary_current_nl.
Print Assumptions multiple_empty_scopes_keep_state_and_log.
