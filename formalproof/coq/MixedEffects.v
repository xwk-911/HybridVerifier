From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall TemplateCall CallArguments SourceCall AssignmentCPS
  ProgramExec StorageShape CallBoundary HybridCallBoundary HybridEffects MixedAssertions MixedContractKinds MixedCallBoundary MixedTemplateCall
  MixedProgram MixedPreconditions.
Import ListNotations.
Set Implicit Arguments.

(* Event mode follows the selected full contract alternative. It is unrelated
   to the caller's current isHybrid bit or inactive NL branches. *)
Lemma traced_mixed_call_frame kind before consumed protected after :
  mixed_call_effect kind before consumed protected after ->traced_frame[Called kind consumed protected]before after.
Proof.
  destruct kind; intro Effect; constructor.
  - exact(protected_environment Effect).
  - intros a Own Away; pose proof(Forall_inv Away)as Protected.
    split; [apply(protected_permission Effect)|apply(protected_memory Effect)]; exact Protected.
  - exact(call_frame_environment Effect).
  - intros a Own Away; pose proof(Forall_inv Away)as Outside.
    split; [apply(call_frame_permission Effect)|apply(call_frame_memory Effect)]; split; assumption.
Qed.
Lemma traced_mixed_call_storage kind before consumed protected after :
  mixed_call_effect kind before consumed protected after ->traced_storage[Called kind consumed protected]before after.
Proof.
  intros Effect a T init Away[Own[N Shape]].
  assert(events_preserve[Called kind consumed protected]a)as Preserved.
  { constructor; [|constructor]; exact(Forall_inv Away). }
  destruct(@traced_memory _ _ _(@traced_mixed_call_frame kind before consumed protected after Effect)a Own Preserved)as[O M].
  split; [exact O|]. split; [exact N|]. rewrite <-M; exact Shape.
Qed.

Inductive mixed_effect_run pred nl specs (impl : function_semantics) rho : world -> program -> world -> list memory_event -> Prop :=
  | ME_skip w : mixed_effect_run pred nl specs impl rho w PSkip w []
  | ME_assign w w' loc l e T a v : addresses rho w l a -> cevaluates rho w e v -> concrete_write w a T v w' ->
      mixed_effect_run pred nl specs impl rho w (PAssign loc l e T) w' [Wrote a]
  | ME_call w middle w' loc fn es x T values address result pc kind :
      arguments_evaluate rho w es values -> wenv w x=Some address -> subperm pc (wperm w) ->
      mixed_kind_meaning pred nl rho values w (mrequires(specs fn)) kind pc ->
      impl fn values w result middle ->
      mixed_call_effect kind w pc (mprivate(specs fn) values w) middle ->
      concrete_write middle address T result w' ->
      mixed_effect_run pred nl specs impl rho w (PCall loc fn es x T) w'
        [Called kind pc (mprivate(specs fn) values w); Wrote address]
  | ME_seq w w1 w2 a b ea eb : mixed_effect_run pred nl specs impl rho w a w1 ea ->
      mixed_effect_run pred nl specs impl rho w1 b w2 eb -> mixed_effect_run pred nl specs impl rho w (PSeq a b) w2 (ea++eb)
  | ME_if_true w w' g a b v eff : cevaluates rho w g v -> v<>0 ->
      mixed_effect_run pred nl specs impl rho w a w' eff -> mixed_effect_run pred nl specs impl rho w (PIf g a b) w' eff
  | ME_if_false w w' g a b eff : cevaluates rho w g 0 ->
      mixed_effect_run pred nl specs impl rho w b w' eff -> mixed_effect_run pred nl specs impl rho w (PIf g a b) w' eff.
Lemma mixed_effect_run_is_actual pred nl specs impl rho w p w' events :
  mixed_effect_run pred nl specs impl rho w p w' events -> program_runs impl rho w p w'.
Proof. intro E; induction E; try (econstructor; eauto; fail). constructor; exists a,v; auto. Qed.
Theorem actual_mixed_run_has_effects pred nl specs impl rho w p w' :
  (forall fn, mixed_declared_contract pred nl impl fn (mprivate(specs fn)) (mrequires(specs fn)) (mensures(specs fn))) ->
  program_runs impl rho w p w' -> mixed_calls_ready pred nl specs impl rho w p ->
  exists events, mixed_effect_run pred nl specs impl rho w p w' events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - exists []; constructor.
  - destruct H as [address [value [Addr [Eval Write]]]]; eexists; econstructor; eauto.
  - destruct (Ready values H) as [pc [Sub Pre]].
    destruct(@mixed_kind_exists(mrequires(specs fn))pred nl rho values w pc Pre)as[kind Kind].
    destruct (proj2(Contracts fn rho values w pc kind Sub Kind) result middle H1) as [pp [Frame Rest]].
    eexists; econstructor; eauto.
  - destruct Ready as [Ra Rb]; destruct (IHRun1 Ra) as [ea Ea]; destruct (IHRun2 (Rb _ Run1)) as [eb Eb].
    exists (ea++eb); econstructor; eauto.
  - destruct (IHRun (proj1(Ready v H) H0)) as [eff E]; exists eff; eapply ME_if_true; eauto.
  - destruct (IHRun (proj2(Ready 0 H) eq_refl)) as [eff E]; exists eff; eapply ME_if_false; eauto.
Qed.
Theorem mixed_effects_preserve pred nl specs impl rho w p w' events :
  mixed_effect_run pred nl specs impl rho w p w' events -> traced_frame events w w' /\ traced_storage events w w'.
Proof.
  intro E; induction E.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - split; [eapply traced_write_frame|eapply traced_write_storage]; eauto.
  - split.
    + apply (@traced_frame_trans [Called kind pc (mprivate(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_mixed_call_frame|eapply traced_write_frame]; eauto.
    + apply (@traced_storage_trans [Called kind pc (mprivate(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_mixed_call_storage|eapply traced_write_storage]; eauto.
  - destruct IHE1 as [Fa Sa]; destruct IHE2 as [Fb Sb]; split; [eapply traced_frame_trans|eapply traced_storage_trans]; eauto.
  - exact IHE.
  - exact IHE.
Qed.
Theorem verified_mixed_execution_has_effects p pred nl impl cert check wu cu specs code s w rho n log Q final w' :
  mixed_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s -> below n (mixed_program_vars specs p) ->
  (forall next, preserves_log(Q next)) ->
  exec_mixed_program pred nl cert check wu cu specs code s p n log Q=(true,final) -> log_valid pred nl final ->
  program_runs impl rho w p w' -> exists events,
    mixed_effect_run pred nl specs impl rho w p w' events /\ traced_frame events w w' /\ traced_storage events w w'.
Proof.
  intros Interfaces Model Wf Bs Bp Keep Run Valid Actual.
  pose proof (@exec_mixed_calls_ready p pred nl impl cert check wu cu specs code s w rho n log Q final
    Interfaces Model Wf Bs Bp Keep Run Valid) as Ready.
  destruct (@actual_mixed_run_has_effects pred nl specs impl rho w p w' (mixed_program_contracts Interfaces) Actual Ready) as [events E].
  exists events; split; [exact E|apply (mixed_effects_preserve E)].
Qed.
