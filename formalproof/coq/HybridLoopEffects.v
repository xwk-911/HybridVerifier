From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec SourceCall HybridContracts HybridTemplateCall
  HybridProgram HybridPreconditions HybridEffects GuardedInvariant LoopBackedge LoopEntry LoopPrefixes Havoc HavocExit HybridHavoc.
Import ListNotations.
Set Implicit Arguments.

Theorem guarded_body_calls_ready pred nl impl rho cert check wu cu specs code keep select s w invariant guard body
    value n po pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) -> below n (hybrid_program_vars specs body) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 ->
  check_guarded_body pred nl cert check wu cu specs code keep select s invariant guard body n log=(true,final) ->
  log_valid pred nl final -> hybrid_calls_ready pred nl specs impl rho w body.
Proof.
  intros Interfaces Model Wf Bs Bi Bg Bb Heap Subo Inv Subc D Guard Nonzero Run Valid.
  destruct (@well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log
    (fun next out ll=>check_loop_body pred nl cert check wu cu specs code keep select out invariant guard body next ll) final
    (program_solver Interfaces) Model Wf Bs Bi Bg Heap Subo Inv Subc D Guard Nonzero
    ltac:(intros next out ll v H; apply check_loop_body_keeps_log,H) Run Valid)
    as [rho1 [next [out [ll [lf [Agree [Le [Bo [Mo [Wo [Next [Vl Vf]]]]]]]]]]]].
  apply (@hybrid_calls_ready_rebase pred nl specs impl rho rho1 w n body Agree Bb).
  exact (@exec_hybrid_calls_ready body pred nl impl cert check wu cu specs code out w rho1 next ll
    (fun ns st logs=>check_backedge pred nl cert check keep select st invariant guard ns logs) lf
    Interfaces Mo Wo Bo (@below_mono n next _ Le Bb)
    ltac:(intros ns st logs v H; apply check_backedge_keeps_log,H) Next Vf).
Qed.

Inductive hybrid_effect_prefix pred nl specs impl rho guard body : nat -> world -> world -> list memory_event -> Prop :=
  | HEP_stop w : hybrid_effect_prefix pred nl specs impl rho guard body 0 w w []
  | HEP_step k w w1 w2 value first rest : cevaluates rho w guard value -> value<>0 ->
      hybrid_effect_run pred nl specs impl rho w body w1 first ->
      hybrid_effect_prefix pred nl specs impl rho guard body k w1 w2 rest ->
      hybrid_effect_prefix pred nl specs impl rho guard body (S k) w w2 (first++rest).
Lemma hybrid_effect_prefix_is_actual pred nl specs impl rho guard body count before after events :
  hybrid_effect_prefix pred nl specs impl rho guard body count before after events ->
  while_prefix impl rho guard body count before after.
Proof.
  intro E; induction E; [constructor|]. econstructor; [exact H|exact H0|apply (hybrid_effect_run_is_actual H1)|exact IHE].
Qed.
Theorem hybrid_prefix_preserves pred nl specs impl rho guard body count before after events :
  hybrid_effect_prefix pred nl specs impl rho guard body count before after events ->
  traced_frame events before after /\ traced_storage events before after.
Proof.
  intro E; induction E.
  - split; [apply traced_frame_refl|intros a T init _ Shape; exact Shape].
  - destruct (hybrid_effects_preserve H1) as [Frame Shape]; destruct IHE as [Frame' Shape']; split;
      [eapply traced_frame_trans|eapply traced_storage_trans]; eauto.
Qed.
Theorem actual_prefix_has_hybrid_effects pred nl specs impl rho guard body count before after :
  (forall fn, hybrid_declared_contract pred nl impl fn (hprivate(specs fn)) (hrequires(specs fn)) (hensures(specs fn))) ->
  while_prefix impl rho guard body count before after ->
  (forall k reached, while_prefix impl rho guard body k before reached ->
    forall v, cevaluates rho reached guard v -> v<>0 -> hybrid_calls_ready pred nl specs impl rho reached body) ->
  exists events, hybrid_effect_prefix pred nl specs impl rho guard body count before after events.
Proof.
  intros Contracts Prefix; induction Prefix; intro Ready.
  - exists []; constructor.
  - destruct (@actual_hybrid_run_has_effects pred nl specs impl rho w body w1 Contracts H1
      (Ready 0 w (WP_zero impl rho guard body w) value H H0)) as [first First].
    destruct (IHPrefix ltac:(intros k reached Actual v Eval N; eapply (Ready(S k) reached); [econstructor; eauto|exact Eval|exact N]))
      as [rest Rest].
    exists (first++rest); econstructor; eauto.
Qed.
Theorem hybrid_prefix_body_seed pred nl specs impl rho guard body count before after events s n keep selected :
  predicates_local pred -> hybrid_effect_prefix pred nl specs impl rho guard body count before after events ->
  models pred nl rho s before -> bounded_state n s ->
  traced_heap_scope selected pred rho before events (filter keep(h(freeze s))) ->
  exists rho', agrees_below n rho rho' /\ n<=snd(loop_seed keep selected s n) /\
    models pred nl rho' (fst(loop_seed keep selected s n)) after /\
    heap_wf(freeze(fst(loop_seed keep selected s n))) /\
    bounded_state (snd(loop_seed keep selected s n)) (fst(loop_seed keep selected s n)).
Proof.
  intros Local Prefix Model Bound Scope; destruct (hybrid_prefix_preserves Prefix) as [Frame Shape].
  eapply traced_loop_body_seed; eauto.
Qed.
Theorem hybrid_prefix_exit_seed pred nl specs impl rho guard body count before after events consumed s n check selected :
  predicates_local pred -> symcheck_sound check ->
  hybrid_effect_prefix pred nl specs impl rho guard body count before after events ->
  symbolic_models pred rho (freeze s) (transfer before consumed) -> heap_wf(freeze s) -> bounded_state n s ->
  traced_heap_scope selected pred rho before events (h(freeze s)) ->
  (forall a, subtract_perm (wperm before) consumed a ->
    (forall t, In t (havoc_addresses selected(h(freeze s))) -> a<>denote rho t) -> events_preserve events a) ->
  exists rho', agrees_below n rho rho' /\ n<=snd(loop_exit_seed check selected s n) /\
    models pred nl rho' (fst(loop_exit_seed check selected s n)) after /\
    heap_wf(freeze(fst(loop_exit_seed check selected s n))) /\
    bounded_state (snd(loop_exit_seed check selected s n)) (fst(loop_exit_seed check selected s n)).
Proof.
  intros Local Sound Prefix Model Wf Bound Scope Covered; destruct (hybrid_prefix_preserves Prefix) as [Frame Shape].
  eapply traced_loop_exit_seed; eauto.
Qed.
