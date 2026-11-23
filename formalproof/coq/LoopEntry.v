From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame ProgramExec HybridContracts HybridProgram
  GuardedInvariant LoopBackedge.
Import ListNotations.
Set Implicit Arguments.
Definition check_guarded_body pred nl cert check wu cu specs code keep select s invariant guard body n log :=
  well_formed_guarded check s invariant guard n log (fun next out ll=>
    check_loop_body pred nl cert check wu cu specs code keep select out invariant guard body next ll).
Lemma check_guarded_body_keeps_log pred nl cert check wu cu specs code keep select s invariant guard body n log v :
  In v log -> In v (snd(check_guarded_body pred nl cert check wu cu specs code keep select s invariant guard body n log)).
Proof.
  apply well_formed_guarded_keeps_log; intros next out ll vc Member; apply check_loop_body_keeps_log,Member.
Qed.
Theorem guarded_body_sound pred nl impl rho cert check wu cu specs code keep select s w invariant guard body
    value n po pc log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) -> below n (hybrid_program_vars specs body) ->
  heap_meaning pred rho (h(freeze s)) (wmem w) po -> subperm po (wperm w) ->
  hybrid_meaning pred nl rho w invariant pc -> subperm pc (wperm w) -> disjoint pc po ->
  cevaluates rho w guard value -> value<>0 ->
  check_guarded_body pred nl cert check wu cu specs code keep select s invariant guard body n log=(true,final) ->
  log_valid pred nl final ->
  program_safe impl rho w body /\ forall after, program_runs impl rho w body after ->
    (exists value, cevaluates rho after guard value) /\
    exists pc, subperm pc (wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Model Wf Bs Bi Bg Bbody Heap Subo Inv Subc D Guard Nonzero Run Valid.
  destruct (@well_formed_guarded_sound pred nl rho check s w invariant guard value n po pc log
    (fun next out ll=>check_loop_body pred nl cert check wu cu specs code keep select out invariant guard body next ll) final
    (program_solver Interfaces) Model Wf Bs Bi Bg Heap Subo Inv Subc D Guard Nonzero
    ltac:(intros next out ll v H; apply check_loop_body_keeps_log,H) Run Valid)
    as [rho1 [next [out [ll [lf [Agree [Le [Bo [Mo [Wo [Next [Vl Vf]]]]]]]]]]]].
  destruct (@checked_body_preserves_invariant pred nl impl rho1 cert check wu cu specs code keep select out w invariant guard body
    next ll lf Interfaces Mo Wo Bo (@below_mono n next _ Le Bbody) (@below_mono n next _ Le Bi)
    (@below_mono n next _ Le Bg) Next Vf) as [Safe All].
  split.
  - eapply (@hybrid_safe_agree body specs impl rho1 rho w); [intros x H; apply Agree,Bbody,H|exact Safe].
  - intros after Actual.
    assert (program_runs impl rho1 w body after) as Actual1.
    { eapply (@hybrid_runs_agree specs impl rho rho1); [exact Actual|exact (bounded_agreement Bbody Agree)]. }
    destruct (All after Actual1) as [[v Eval] [p [Sub Target]]]; split.
    + exists v; eapply cevaluates_agree; [intros x H; apply Agree,Bg,H|exact Eval].
    + exists p; split; [exact Sub|].
      apply (@hybrid_meaning_agree invariant pred nl rho rho1 after p (bounded_agreement Bi Agree)); exact Target.
Qed.
