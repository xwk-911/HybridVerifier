From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame ProgramExec HybridContracts HybridProgram GuardedInvariant LoopEntry.
Import ListNotations.
Set Implicit Arguments.

Inductive while_prefix impl rho guard body : nat -> world -> world -> Prop :=
  | WP_zero w : while_prefix impl rho guard body 0 w w
  | WP_step count w w1 after value : cevaluates rho w guard value -> value<>0 ->
      program_runs impl rho w body w1 -> while_prefix impl rho guard body count w1 after ->
      while_prefix impl rho guard body (S count) w after.
Definition while_prefix_safe impl rho guard body initial := forall count after,
  while_prefix impl rho guard body count initial after ->
  exists value, cevaluates rho after guard value /\ (value<>0 -> program_safe impl rho after body).
Definition calls_preserve_environment (impl : TemplateCall.function_semantics) :=
  forall fn values before result after, impl fn values before result after -> wenv after=wenv before.
Lemma body_preserves_environment impl rho before body after :
  calls_preserve_environment impl -> program_runs impl rho before body after -> wenv after=wenv before.
Proof.
  intros Calls Run; induction Run.
  - reflexivity.
  - destruct H as [a [v [Addr [Eval Write]]]]; inversion Write; reflexivity.
  - inversion H2; subst; cbn; eapply Calls; exact H1.
  - congruence.
  - exact IHRun.
  - exact IHRun.
Qed.
Definition empty_loop_base gamma ps := State(Snapshot false [] [] [] gamma ps) [].
Lemma empty_base_changes_world pred nl rho gamma ps before after :
  models pred nl rho (empty_loop_base gamma ps) before -> wenv after=wenv before ->
  models pred nl rho (empty_loop_base gamma ps) after.
Proof.
  intros [H [O [Env [Path NL]]]] Equal.
  split; [exists (fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [rewrite Equal; exact Env|]. split; [exact Path|constructor].
Qed.

(* First finite-prefix theorem for complete resource invariants: no private
   heap is retained in this base. Its only persistent components are gamma
   and the old pure facts. Havoc/private-frame cutpoints are a separate, still
   required generalization; this theorem is not the whole source while rule. *)
Theorem checked_empty_base_loop_prefixes pred nl impl rho cert check wu cu specs code keep select gamma ps
    initial invariant guard body n log final :
  hybrid_interfaces pred nl cert check wu cu specs impl -> calls_preserve_environment impl ->
  models pred nl rho (empty_loop_base gamma ps) initial -> bounded_state n (empty_loop_base gamma ps) ->
  below n (hybrid_vars invariant) -> below n (cexpr_vars guard) -> below n (hybrid_program_vars specs body) ->
  (exists pc, subperm pc (wperm initial) /\ hybrid_meaning pred nl rho initial invariant pc) ->
  (exists value, cevaluates rho initial guard value) ->
  check_guarded_body pred nl cert check wu cu specs code keep select (empty_loop_base gamma ps)
    invariant guard body n log=(true,final) -> log_valid pred nl final ->
  while_prefix_safe impl rho guard body initial /\
  forall count after, while_prefix impl rho guard body count initial after ->
    exists pc, subperm pc (wperm after) /\ hybrid_meaning pred nl rho after invariant pc.
Proof.
  intros Interfaces Calls Model Bound Bi Bg Bb InitialInv InitialGuard Run Valid.
  assert (forall w pc value,
    models pred nl rho (empty_loop_base gamma ps) w -> subperm pc (wperm w) -> hybrid_meaning pred nl rho w invariant pc ->
    cevaluates rho w guard value -> value<>0 ->
    program_safe impl rho w body /\ forall after, program_runs impl rho w body after ->
      models pred nl rho (empty_loop_base gamma ps) after /\
      (exists v, cevaluates rho after guard v) /\
      exists p, subperm p (wperm after) /\ hybrid_meaning pred nl rho after invariant p) as Step.
  { intros w pc value M Sub Inv Guard Nonzero.
    destruct (@guarded_body_sound pred nl impl rho cert check wu cu specs code keep select (empty_loop_base gamma ps) w
      invariant guard body value n (fun _=>False) pc log final Interfaces M
      ltac:(split; [constructor|reflexivity]) Bound Bi Bg Bb
      ltac:(intros a F; contradiction) ltac:(intros a F; contradiction) Inv Sub
      ltac:(intros a H F; contradiction) Guard Nonzero Run Valid) as [Safe All].
    split; [exact Safe|]. intros after Actual; split.
    - eapply empty_base_changes_world; [exact M|eapply body_preserves_environment; eauto].
    - exact (All after Actual). }
  assert (forall count start after, while_prefix impl rho guard body count start after ->
    models pred nl rho (empty_loop_base gamma ps) start ->
    (exists pc, subperm pc (wperm start) /\ hybrid_meaning pred nl rho start invariant pc) ->
    (exists value, cevaluates rho start guard value) ->
    models pred nl rho (empty_loop_base gamma ps) after /\
    (exists value, cevaluates rho after guard value) /\
    exists pc, subperm pc (wperm after) /\ hybrid_meaning pred nl rho after invariant pc) as Prefix.
  { intros count start after Trace; induction Trace; intros M Inv Guard.
    - tauto.
    - destruct Inv as [pc [Sub Inv]].
      destruct (Step w pc value M Sub Inv H H0) as [Safe All].
      destruct (All w1 H1) as [M1 [G1 I1]]; apply IHTrace; assumption. }
  split.
  - intros count after Trace.
    destruct (Prefix count initial after Trace Model InitialInv InitialGuard) as [M [[v Guard] [pc [Sub Inv]]]].
    exists v; split; [exact Guard|]. intro Enabled; exact (proj1(Step after pc v M Sub Inv Guard Enabled)).
  - intros count after Trace; exact (proj2(proj2(Prefix count initial after Trace Model InitialInv InitialGuard))).
Qed.
