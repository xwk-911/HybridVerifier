From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport MemoryFrame WriteCPS WriteBounds
  CallBoundary ReturnCall CallBounds CallArguments TemplateCall SourceCall AssignmentCPS ProgramExec ProgramContracts HavocExit.
Import ListNotations.
Set Implicit Arguments.
Definition effect_trace := list permission.
Definition touches (effects : effect_trace) a := exists p, In p effects /\ p a.
Record effect_frame (effects : effect_trace) (before after : world) : Prop := EffectFrame {
  effects_env : wenv after=wenv before;
  effects_away : forall a, wperm before a -> ~touches effects a ->
    wperm after a /\ wmem before a=wmem after a }.
Lemma touches_app a b x : touches (a++b) x <-> touches a x \/ touches b x.
Proof. unfold touches; setoid_rewrite in_app_iff; firstorder. Qed.
Lemma effect_frame_refl w : effect_frame [] w w.
Proof. constructor; [reflexivity|intros a H _; auto]. Qed.
Lemma effect_frame_trans a b w w1 w2 : effect_frame a w w1 -> effect_frame b w1 w2 -> effect_frame (a++b) w w2.
Proof.
  intros [Ea Aa] [Eb Ab]; constructor; [now rewrite Eb,Ea|]. intros x Own Away.
  assert (~touches a x /\ ~touches b x) as [Na Nb] by (rewrite touches_app in Away; tauto).
  destruct (Aa x Own Na) as [O1 M1]; destruct (Ab x O1 Nb) as [O2 M2]; split; [exact O2|congruence].
Qed.
Lemma write_effect_frame w a T v w' : concrete_write w a T v w' -> effect_frame [fun b=>b=a] w w'.
Proof.
  intro Write; inversion Write; subst; constructor; [reflexivity|]. intros b Own Away; split; [exact Own|].
  cbn; unfold write; destruct (Nat.eq_dec b a) as [Eq|Neq]; [|reflexivity].
  exfalso; apply Away; exists (fun b=>b=a); split; [left; reflexivity|exact Eq].
Qed.
Lemma call_effect_frame w pc middle : call_frame_effect w pc middle -> effect_frame [pc] w middle.
Proof.
  intros Frame; constructor; [exact (call_frame_environment Frame)|]. intros a Own Away.
  assert (~pc a) as N by (intro H; apply Away; exists pc; split; [left; reflexivity|exact H]).
  split; [apply (call_frame_permission Frame)|apply (call_frame_memory Frame)]; split; assumption.
Qed.

(* This trace records actual write targets and the actual precondition footprint
   selected for each call. It decorates concrete executions; it is not a new
   symbolic execution relation or a precondition for its soundness. *)
Inductive program_effect_run pred specs (impl : function_semantics) rho : world -> program -> world -> effect_trace -> Prop :=
  | PE_skip w : program_effect_run pred specs impl rho w PSkip w []
  | PE_assign w w' loc l e T a v : addresses rho w l a -> cevaluates rho w e v -> concrete_write w a T v w' ->
      program_effect_run pred specs impl rho w (PAssign loc l e T) w' [fun b=>b=a]
  | PE_call w middle w' loc fn es x T values address result pc :
      arguments_evaluate rho w es values -> wenv w x=Some address ->
      subperm pc (wperm w) -> formula_meaning pred rho values (requires (specs fn)) (wmem w) pc ->
      impl fn values w result middle -> call_frame_effect w pc middle -> concrete_write middle address T result w' ->
      program_effect_run pred specs impl rho w (PCall loc fn es x T) w' [pc;fun b=>b=address]
  | PE_seq w w1 w2 a b ea eb : program_effect_run pred specs impl rho w a w1 ea ->
      program_effect_run pred specs impl rho w1 b w2 eb -> program_effect_run pred specs impl rho w (PSeq a b) w2 (ea++eb)
  | PE_if_true w w' g a b v eff : cevaluates rho w g v -> v<>0 ->
      program_effect_run pred specs impl rho w a w' eff -> program_effect_run pred specs impl rho w (PIf g a b) w' eff
  | PE_if_false w w' g a b eff : cevaluates rho w g 0 ->
      program_effect_run pred specs impl rho w b w' eff -> program_effect_run pred specs impl rho w (PIf g a b) w' eff.
Lemma effect_run_is_actual pred specs impl rho w p w' eff : program_effect_run pred specs impl rho w p w' eff ->
  program_runs impl rho w p w'.
Proof.
  intro E; induction E; try (econstructor; eauto; fail).
  constructor; exists a,v; auto.
Qed.
Theorem actual_run_has_effect_trace pred specs impl rho w p w' :
  (forall fn, declared_contract pred impl fn (requires (specs fn)) (ensures (specs fn))) ->
  program_runs impl rho w p w' -> calls_ready pred specs impl rho w p ->
  exists eff, program_effect_run pred specs impl rho w p w' eff.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - exists []; constructor.
  - destruct H as [address [value [Addr [Eval Write]]]]; eexists; econstructor; eauto.
  - destruct (Ready values H) as [pc [Sub Pre]].
    destruct (proj2 (Contracts fn rho values w pc Sub Pre) result middle H1) as [pp [Frame Rest]].
    eexists; econstructor; eauto.
  - destruct Ready as [Ra Rb]; destruct (IHRun1 Ra) as [ea Ea]; destruct (IHRun2 (Rb _ Run1)) as [eb Eb].
    exists (ea++eb); econstructor; eauto.
  - destruct (IHRun (proj1 (Ready v H) H0)) as [eff E]; exists eff; eapply PE_if_true; eauto.
  - destruct (IHRun (proj2 (Ready 0 H) eq_refl)) as [eff E]; exists eff; eapply PE_if_false; eauto.
Qed.
Theorem effect_run_preserves_frame pred specs impl rho w p w' eff :
  program_effect_run pred specs impl rho w p w' eff -> effect_frame eff w w'.
Proof.
  intro E; induction E.
  - apply effect_frame_refl.
  - eapply write_effect_frame; eauto.
  - apply (@effect_frame_trans [pc] [fun b=>b=address] w middle w');
      [apply call_effect_frame|eapply write_effect_frame]; eauto.
  - eapply effect_frame_trans; eauto.
  - exact IHE.
  - exact IHE.
Qed.
Theorem verified_execution_has_frame p pred nl impl cert check wu cu specs code s w rho n log Q final w' :
  program_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf (freeze s) -> bounded_state n s -> below n (program_vars specs p) ->
  (forall next, preserves_log (Q next)) ->
  exec_program pred cert check wu cu specs code s p n log Q=(true,final) -> log_valid pred nl final ->
  program_runs impl rho w p w' -> exists eff,
    program_effect_run pred specs impl rho w p w' eff /\ effect_frame eff w w'.
Proof.
  intros Interfaces Model Wf Bs Bp Keep Run Valid Actual.
  pose proof (@exec_program_calls_ready p pred nl impl cert check wu cu specs code s w rho n log Q final
    Interfaces Model Wf Bs Bp Keep Run Valid) as Ready.
  destruct (@actual_run_has_effect_trace pred specs impl rho w p w' (program_contracts Interfaces) Actual Ready) as [eff E].
  exists eff; split; [exact E|eapply effect_run_preserves_frame; exact E].
Qed.

(* Consumption removes the invariant's footprint before havoc. Only the
   effects on its RESIDUAL ownership need to be accounted for by modified
   local addresses. Thus object writes covered by the invariant are allowed. *)
Theorem residual_effects_give_havoc_frame rho targets eff before after consumed :
  effect_frame eff before after ->
  (forall a, subtract_perm (wperm before) consumed a -> touches eff a ->
    exists t, In t targets /\ a=denote rho t) ->
  havoc_frame rho targets (transfer before consumed) after.
Proof.
  intros [Env Away] Covered; constructor; [exact Env|]. intros a Residual NoTarget.
  apply Away; [exact (proj1 Residual)|]. intro Touched.
  destruct (Covered a Residual Touched) as [t [Member Eq]]. exact (NoTarget t Member Eq).
Qed.

(* Arbitrarily many finite completed iterations. This lemma assumes neither
   termination of the while loop nor a bound on its iteration count. *)
Inductive loop_effect_prefix pred specs impl rho guard body : nat -> world -> world -> effect_trace -> Prop :=
  | LE_stop w : loop_effect_prefix pred specs impl rho guard body 0 w w []
  | LE_step k w w1 w2 v e1 er : cevaluates rho w guard v -> v<>0 ->
      program_effect_run pred specs impl rho w body w1 e1 ->
      loop_effect_prefix pred specs impl rho guard body k w1 w2 er ->
      loop_effect_prefix pred specs impl rho guard body (S k) w w2 (e1++er).
Theorem loop_prefix_preserves_frame pred specs impl rho guard body k w w' eff :
  loop_effect_prefix pred specs impl rho guard body k w w' eff -> effect_frame eff w w'.
Proof.
  intro Prefix; induction Prefix; [apply effect_frame_refl|].
  eapply effect_frame_trans; [eapply effect_run_preserves_frame; eauto|exact IHPrefix].
Qed.
