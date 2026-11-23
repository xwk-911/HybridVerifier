From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall TemplateCall CallArguments SourceCall AssignmentCPS
  ProgramExec StorageShape CallBoundary HybridCallBoundary HybridEffects MixedAssertions MixedContractKinds MixedCallBoundary MixedTemplateCall
  MixedProgram MixedPreconditions.
Import ListNotations.
Set Implicit Arguments.

From HybridQCP Require Import RecursiveReadPredicates PartitionedSourceProgram PartitionedSourceTemplateCall ReadSourceAssertions MixedEffects.
From HybridQCP Require Import PartitionedSourcePreconditions.
(* The current source contract exports only protected_call_effect. The true
   event records that precise interface, not a claim about the formula's mode. *)
Inductive partitioned_effect_run pred nl specs (impl : function_semantics) rho : world -> program -> world -> list memory_event -> Prop :=
  | PE_skip w : partitioned_effect_run pred nl specs impl rho w PSkip w []
  | PE_assign w w' loc l e T a v : addresses rho w l a -> cevaluates rho w e v -> concrete_write w a T v w' ->
      partitioned_effect_run pred nl specs impl rho w (PAssign loc l e T) w' [Wrote a]
  | PE_call w middle w' loc fn es x T values address result pc :
      arguments_evaluate rho w es values -> wenv w x=Some address -> subperm pc (wperm w) ->
      read_source_meaning pred nl rho values w (ps_requires(specs fn)) pc ->
      impl fn values w result middle ->
      protected_call_effect w (ps_private(specs fn) values w) middle ->
      concrete_write middle address T result w' ->
      partitioned_effect_run pred nl specs impl rho w (PCall loc fn es x T) w'
        [Called true pc (ps_private(specs fn) values w); Wrote address]
  | PE_seq w w1 w2 a b ea eb : partitioned_effect_run pred nl specs impl rho w a w1 ea ->
      partitioned_effect_run pred nl specs impl rho w1 b w2 eb -> partitioned_effect_run pred nl specs impl rho w (PSeq a b) w2 (ea++eb)
  | PE_if_true w w' g a b v eff : cevaluates rho w g v -> v<>0 ->
      partitioned_effect_run pred nl specs impl rho w a w' eff -> partitioned_effect_run pred nl specs impl rho w (PIf g a b) w' eff
  | PE_if_false w w' g a b eff : cevaluates rho w g 0 ->
      partitioned_effect_run pred nl specs impl rho w b w' eff -> partitioned_effect_run pred nl specs impl rho w (PIf g a b) w' eff.
Lemma partitioned_effect_run_is_actual pred nl specs impl rho w p w' events :
  partitioned_effect_run pred nl specs impl rho w p w' events -> program_runs impl rho w p w'.
Proof. intro E; induction E; try (econstructor; eauto; fail). constructor; exists a,v; auto. Qed.
Theorem actual_partitioned_run_has_effects pred nl specs impl rho w p w' :
  (forall fn, source_declared_contract pred nl impl fn (ps_private(specs fn)) (ps_requires(specs fn)) (ps_ensures(specs fn))) ->
  program_runs impl rho w p w' -> partitioned_calls_ready pred nl specs impl rho w p ->
  exists events, partitioned_effect_run pred nl specs impl rho w p w' events.
Proof.
  intros Contracts Run; induction Run; intro Ready; cbn in Ready.
  - exists []; constructor.
  - destruct H as [address [value [Addr [Eval Write]]]]; eexists; econstructor; eauto.
  - destruct (Ready values H) as [pc [Sub Pre]].
    destruct (proj2(Contracts fn rho values w pc Sub Pre) result middle H1) as [pp [Frame Rest]].
    eexists; econstructor; eauto.
  - destruct Ready as [Ra Rb]; destruct (IHRun1 Ra) as [ea Ea]; destruct (IHRun2 (Rb _ Run1)) as [eb Eb].
    exists (ea++eb); econstructor; eauto.
  - destruct (IHRun (proj1(Ready v H) H0)) as [eff E]; exists eff; eapply PE_if_true; eauto.
  - destruct (IHRun (proj2(Ready 0 H) eq_refl)) as [eff E]; exists eff; eapply PE_if_false; eauto.
Qed.
Theorem partitioned_effects_preserve pred nl specs impl rho w p w' events :
  partitioned_effect_run pred nl specs impl rho w p w' events -> traced_frame events w w' /\ traced_storage events w w'.
Proof.
  intro E; induction E.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - split; [eapply traced_write_frame|eapply traced_write_storage]; eauto.
  - split.
    + apply (@traced_frame_trans [Called true pc (ps_private(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_mixed_call_frame|eapply traced_write_frame]; eauto.
    + apply (@traced_storage_trans [Called true pc (ps_private(specs fn) values w)] [Wrote address] w middle w');
        [eapply traced_mixed_call_storage|eapply traced_write_storage]; eauto.
  - destruct IHE1 as [Fa Sa]; destruct IHE2 as [Fb Sb]; split; [eapply traced_frame_trans|eapply traced_storage_trans]; eauto.
  - exact IHE.
  - exact IHE.
Qed.

Theorem verified_partitioned_execution_has_effects fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final w' demand checker :
 partitioned_interfaces canonical table nl cert check wu cu specs impl demand checker ->
 models(recursive_read_predicates canonical table nl)nl rho s w ->heap_wf(freeze s) ->bounded_state n s ->below n(partitioned_program_vars specs p) ->
 (forall next,preserves_log(Q next)) ->
 exec_partitioned_program fuel canonical table nl cert check wu cu specs code s p n log Q=(true,final) ->
 log_valid(recursive_read_predicates canonical table nl)nl final ->program_runs impl rho w p w' ->
 exists events,partitioned_effect_run(recursive_read_predicates canonical table nl)nl specs impl rho w p w' events /\
 traced_frame events w w' /\traced_storage events w w'.
Proof.
 intros Interfaces Model Wf Bs Bp Keep Run Valid Actual.
 pose proof(@exec_partitioned_calls_ready fuel canonical table p nl impl cert check wu cu specs code s w rho n log Q final demand checker
 Interfaces Model Wf Bs Bp Keep Run Valid)as Ready.
 destruct(@actual_partitioned_run_has_effects(recursive_read_predicates canonical table nl)nl specs impl rho w p w'
 (source_program_contracts Interfaces)Actual Ready)as[events E].
 exists events; split; [exact E|apply(partitioned_effects_preserve E)].
Qed.
