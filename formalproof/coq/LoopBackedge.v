From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision QuantifiedAssertions QuantifiedSupport ProductionBinders
  MemoryFrame EvalWellFormed WriteCPS WriteBounds SourceCall ProgramExec
  HybridContracts HybridProgram.
Import ListNotations.
Set Implicit Arguments.

(* Fig. A9: evaluate the guard at the backedge, retain its checks, and consume
   the invariant from the ORIGINAL body-final snapshot. In particular, the
   guard's temporary optimistic reads and branch assumptions are not imported
   into invariant matching. The fresh supply still advances. *)
Definition checks_only original observed := State (freeze original) (vcs observed).
Definition check_backedge pred nl cert check keep (select : plan_selector) s invariant guard n log :=
  ceval Executing check s guard n log (fun answer=>
    consume_hybrid pred nl cert check keep (checks_only s (output_state answer)) invariant
      (select s [] (next_symbol answer)) (output_log answer) (fun _ log=>(true,log))).
Lemma check_backedge_keeps_log pred nl cert check keep select s invariant guard n log v :
  In v log -> In v (snd (check_backedge pred nl cert check keep select s invariant guard n log)).
Proof.
  apply ceval_keeps_log; intros out vc Member; apply consume_hybrid_keeps_log;
    [intros st ll u H; exact H|exact Member].
Qed.
Theorem check_backedge_sound pred nl rho cert check keep select s w invariant guard n log final :
  symcheck_sound check -> policy_sound pred cert -> models pred nl rho s w -> heap_wf(freeze s) ->
  bounded_state n s -> below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  check_backedge pred nl cert check keep select s invariant guard n log=(true,final) -> log_valid pred nl final ->
  (exists value, cevaluates rho w guard value) /\
  exists pc, subperm pc (wperm w) /\ hybrid_meaning pred nl rho w invariant pc.
Proof.
  intros Sound Policy Model Wf Bs Bi Bg Run Valid.
  set (K := fun answer=>consume_hybrid pred nl cert check keep (checks_only s (output_state answer)) invariant
    (select s [] (next_symbol answer)) (output_log answer) (fun _ log=>(true,log))).
  assert (kont_keeps_log K) as Keep.
  { intros out vc Member; apply consume_hybrid_keeps_log; [intros st ll u H; exact H|exact Member]. }
  destruct (@ceval_sound_wf guard pred nl rho Executing check s w n log K final
    Sound Model Wf Bs Bg ltac:(discriminate) Keep Run Valid)
    as [rho1 [out [lf [Agree [Le [Bo [Bt [Mo [Wo [Guard [Next Vf]]]]]]]]]]].
  assert (models pred nl rho1 (checks_only s (output_state out)) w) as Original.
  { apply (@snapshot_agree pred nl rho rho1 (freeze s) w (bounded_agreement Bs Agree)); exact Model. }
  destruct (@consume_hybrid_sound pred nl rho1 cert check keep (checks_only s (output_state out)) w invariant
    (select s [] (next_symbol out)) (output_log out) (fun _ log=>(true,log)) lf
    Sound Policy Original Wf ltac:(intros st ll v H; exact H) Next Vf)
    as [pc [residual [ll [last [Sub [Inv Rest]]]]]].
  split; [exists (denote rho1 (output_value out)); exact Guard|]. exists pc; split; [exact Sub|].
  apply (@hybrid_meaning_agree invariant pred nl rho rho1 w pc (bounded_agreement Bi Agree)); exact Inv.
Qed.
Definition check_loop_body pred nl cert check wu cu specs code keep select s invariant guard body n log :=
  exec_hybrid_program pred nl cert check wu cu specs code s body n log
    (fun next out ll=>check_backedge pred nl cert check keep select out invariant guard next ll).
Lemma check_loop_body_keeps_log pred nl cert check wu cu specs code keep select s invariant guard body n log v :
  In v log -> In v (snd (check_loop_body pred nl cert check wu cu specs code keep select s invariant guard body n log)).
Proof.
  apply exec_hybrid_program_keeps_log; intros next out ll vc Member; apply check_backedge_keeps_log,Member.
Qed.
Theorem checked_body_preserves_invariant pred nl impl rho cert check wu cu specs code keep select s w invariant guard body n log final :
  hybrid_interfaces pred nl cert check wu cu specs impl ->
  models pred nl rho s w -> heap_wf(freeze s) -> bounded_state n s ->
  below n (hybrid_program_vars specs body) -> below n (hybrid_vars invariant) -> below n (cexpr_vars guard) ->
  check_loop_body pred nl cert check wu cu specs code keep select s invariant guard body n log=(true,final) ->
  log_valid pred nl final ->
  program_safe impl rho w body /\ forall after, program_runs impl rho w body after ->
    (exists value, cevaluates rho after guard value) /\
    exists pc, subperm pc (wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Model Wf Bs Bbody Bi Bg Run Valid.
  destruct (@exec_hybrid_program_sound body pred nl impl cert check wu cu specs code s w rho n log
    (fun next out ll=>check_backedge pred nl cert check keep select out invariant guard next ll) final
    Interfaces Model Wf Bs Bbody ltac:(intros next out ll v H; apply check_backedge_keeps_log,H) Run Valid)
    as [Safe All]; split; [exact Safe|]. intros after Actual.
  destruct (All after Actual) as [rho1 [next [out [ll [lf [Agree [Le [Mo [Wo [Bo [Next [Vl Vf]]]]]]]]]]]].
  destruct (@check_backedge_sound pred nl rho1 cert check keep select out after invariant guard next ll lf
    (program_solver Interfaces) (program_policy Interfaces) Mo Wo Bo
    (@below_mono n next _ Le Bi) (@below_mono n next _ Le Bg) Next Vf)
    as [[value Guard] [pc [Sub Inv]]].
  split.
  - exists value; eapply cevaluates_agree; [|exact Guard]. intros x H; apply Agree,Bg,H.
  - exists pc; split; [exact Sub|].
    apply (@hybrid_meaning_agree invariant pred nl rho rho1 after pc (bounded_agreement Bi Agree)); exact Inv.
Qed.
