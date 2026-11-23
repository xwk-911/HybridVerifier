From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall CallBoundary CallArguments TemplateCall SourceCall AssignmentCPS
  ProgramExec ProgramEffects StorageShape HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall
  HybridSourceCall HybridProgram HybridPreconditions.
Import ListNotations.
Set Implicit Arguments.

(* Positive preservation conditions avoid assuming decidability of arbitrary
   private-region predicates. They record actual effects, not symbolic claims.
   An imprecise call's explicit phi footprint is NOT its modification bound. *)
Inductive memory_event := Wrote (address : nat) | Called (hybrid : bool) (consumed protected : permission).
Definition call_event pre consumed protected := Called (match template_nl pre with Some _=>true | None=>false end) consumed protected.
Definition event_preserves event a := match event with
  | Wrote b=>a<>b | Called false consumed _=>~consumed a | Called true _ protected=>protected a end.
Definition event_preserves_storage event a := match event with Wrote _=>True | _=>event_preserves event a end.
Definition events_preserve events a := Forall (fun event=>event_preserves event a) events.
Definition events_preserve_storage events a := Forall (fun event=>event_preserves_storage event a) events.
Record traced_frame (events : list memory_event) (before after : world) : Prop := TracedFrame {
  traced_environment : wenv after=wenv before;
  traced_memory : forall a, wperm before a -> events_preserve events a ->
    wperm after a /\ wmem before a=wmem after a }.
Definition traced_storage events before after := forall a T initialized,
  events_preserve_storage events a -> storage_shape initialized before a T -> storage_shape initialized after a T.
Lemma traced_frame_refl w : traced_frame [] w w.
Proof. constructor; [reflexivity|intros a H _; auto]. Qed.
Lemma traced_frame_trans ea eb before middle after :
  traced_frame ea before middle -> traced_frame eb middle after -> traced_frame (ea++eb) before after.
Proof.
  intros [Env1 Mem1] [Env2 Mem2]; constructor; [congruence|].
  intros a Own Away; apply Forall_app in Away as [A B].
  destruct (Mem1 a Own A) as [O1 M1]; destruct (Mem2 a O1 B) as [O2 M2]; split; [exact O2|congruence].
Qed.
Lemma traced_write_frame before a T v after : concrete_write before a T v after -> traced_frame [Wrote a] before after.
Proof.
  intro Write; inversion Write; subst; constructor; [reflexivity|].
  intros b Own Away; pose proof (Forall_inv Away) as Different; cbn in Different.
  split; [exact Own|]. cbn; unfold write; destruct (Nat.eq_dec b a); congruence.
Qed.
Lemma traced_call_frame pre before consumed protected after :
  template_call_effect pre before consumed protected after -> traced_frame [call_event pre consumed protected] before after.
Proof.
  unfold template_call_effect,call_event; destruct (template_nl pre); intro Effect; constructor.
  - exact (protected_environment Effect).
  - intros a Own Away; pose proof (Forall_inv Away) as Protected.
    split; [apply (protected_permission Effect)|apply (protected_memory Effect)]; exact Protected.
  - exact (call_frame_environment Effect).
  - intros a Own Away; pose proof (Forall_inv Away) as Not.
    split; [apply (call_frame_permission Effect)|apply (call_frame_memory Effect)]; split; assumption.
Qed.
Lemma traced_write_storage before a T v after : concrete_write before a T v after -> traced_storage [Wrote a] before after.
Proof. intros Write b U init _ Shape; eapply shape_write; eauto. Qed.
Lemma traced_call_storage pre before consumed protected after :
  template_call_effect pre before consumed protected after -> traced_storage [call_event pre consumed protected] before after.
Proof.
  intros Effect a T init Away [Own [N Shape]].
  assert (events_preserve [call_event pre consumed protected] a) as Preserved.
  { constructor; [|constructor]. pose proof (Forall_inv Away) as A.
    unfold call_event in *; destruct (template_nl pre); exact A. }
  destruct (@traced_memory _ _ _ (@traced_call_frame pre before consumed protected after Effect) a Own Preserved) as [O M].
  split; [exact O|]. split; [exact N|]. rewrite <- M; exact Shape.
Qed.
Lemma traced_storage_trans ea eb before middle after :
  traced_storage ea before middle -> traced_storage eb middle after -> traced_storage (ea++eb) before after.
Proof.
  intros A B a T init Away Shape; apply Forall_app in Away as [Aa Ab]; apply B; [exact Ab|apply A; assumption].
Qed.

Inductive hybrid_effect_run pred nl specs (impl : function_semantics) rho : world -> program -> world -> list memory_event -> Prop :=
  | HE_skip w : hybrid_effect_run pred nl specs impl rho w PSkip w []
  | HE_assign w w' loc l e T a v : addresses rho w l a -> cevaluates rho w e v -> concrete_write w a T v w' ->
      hybrid_effect_run pred nl specs impl rho w (PAssign loc l e T) w' [Wrote a]
  | HE_call w middle w' loc fn es x T values address result pc :
      arguments_evaluate rho w es values -> wenv w x=Some address -> subperm pc (wperm w) ->
      hybrid_template_meaning pred nl rho values w (hrequires(specs fn)) pc ->
      impl fn values w result middle ->
      template_call_effect (hrequires(specs fn)) w pc (hprivate(specs fn) values w) middle ->
      concrete_write middle address T result w' ->
      hybrid_effect_run pred nl specs impl rho w (PCall loc fn es x T) w'
        [call_event (hrequires(specs fn)) pc (hprivate(specs fn) values w); Wrote address]
  | HE_seq w w1 w2 a b ea eb : hybrid_effect_run pred nl specs impl rho w a w1 ea ->
      hybrid_effect_run pred nl specs impl rho w1 b w2 eb -> hybrid_effect_run pred nl specs impl rho w (PSeq a b) w2 (ea++eb)
  | HE_if_true w w' g a b v eff : cevaluates rho w g v -> v<>0 ->
      hybrid_effect_run pred nl specs impl rho w a w' eff -> hybrid_effect_run pred nl specs impl rho w (PIf g a b) w' eff
  | HE_if_false w w' g a b eff : cevaluates rho w g 0 ->
      hybrid_effect_run pred nl specs impl rho w b w' eff -> hybrid_effect_run pred nl specs impl rho w (PIf g a b) w' eff.
Lemma hybrid_effect_run_is_actual pred nl specs impl rho w p w' events :
  hybrid_effect_run pred nl specs impl rho w p w' events -> program_runs impl rho w p w'.
Proof. intro E; induction E; try (econstructor; eauto; fail). constructor; exists a,v; auto. Qed.
Theorem actual_hybrid_run_has_effects pred nl specs impl rho w p w' :
  (forall fn, hybrid_declared_contract pred nl impl fn (hprivate(specs fn)) (hrequires(specs fn)) (hensures(specs fn))) ->
  program_runs impl rho w p w' -> hybrid_calls_ready pred nl specs impl rho w p ->
  exists events, hybrid_effect_run pred nl specs impl rho w p w' events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - exists []; constructor.
  - destruct H as [address [value [Addr [Eval Write]]]]; eexists; econstructor; eauto.
  - destruct (Ready values H) as [pc [Sub Pre]].
    destruct (proj2(Contracts fn rho values w pc Sub Pre) result middle H1) as [pp [Frame Rest]].
    eexists; econstructor; eauto.
  - destruct Ready as [Ra Rb]; destruct (IHRun1 Ra) as [ea Ea]; destruct (IHRun2 (Rb _ Run1)) as [eb Eb].
    exists (ea++eb); econstructor; eauto.
  - destruct (IHRun (proj1(Ready v H) H0)) as [eff E]; exists eff; eapply HE_if_true; eauto.
  - destruct (IHRun (proj2(Ready 0 H) eq_refl)) as [eff E]; exists eff; eapply HE_if_false; eauto.
Qed.
Theorem hybrid_effects_preserve pred nl specs impl rho w p w' events :
  hybrid_effect_run pred nl specs impl rho w p w' events -> traced_frame events w w' /\ traced_storage events w w'.
Proof.
  intro E; induction E.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - split; [eapply traced_write_frame|eapply traced_write_storage]; eauto.
  - split.
    + apply (@traced_frame_trans [call_event (hrequires(specs fn)) pc (hprivate(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_call_frame|eapply traced_write_frame]; eauto.
    + apply (@traced_storage_trans [call_event (hrequires(specs fn)) pc (hprivate(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_call_storage|eapply traced_write_storage]; eauto.
  - destruct IHE1 as [Fa Sa]; destruct IHE2 as [Fb Sb]; split; [eapply traced_frame_trans|eapply traced_storage_trans]; eauto.
  - exact IHE.
  - exact IHE.
Qed.
Theorem verified_hybrid_execution_has_effects p pred nl impl cert check wu cu specs code s w rho n log Q final w' :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s -> below n (hybrid_program_vars specs p) ->
  (forall next, preserves_log(Q next)) ->
  exec_hybrid_program pred nl cert check wu cu specs code s p n log Q=(true,final) -> log_valid pred nl final ->
  program_runs impl rho w p w' -> exists events,
    hybrid_effect_run pred nl specs impl rho w p w' events /\ traced_frame events w w' /\ traced_storage events w w'.
Proof.
  intros Interfaces Model Wf Bs Bp Keep Run Valid Actual.
  pose proof (@exec_hybrid_calls_ready p pred nl impl cert check wu cu specs code s w rho n log Q final
    Interfaces Model Wf Bs Bp Keep Run Valid) as Ready.
  destruct (@actual_hybrid_run_has_effects pred nl specs impl rho w p w' (program_contracts Interfaces) Actual Ready) as [events E].
  exists events; split; [exact E|apply (hybrid_effects_preserve E)].
Qed.
