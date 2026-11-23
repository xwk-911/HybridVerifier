From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport MemoryFrame WriteCPS ReturnCall ProgramExec HybridContracts HybridProgram GuardedInvariant LoopEntry
  LoopPrefixes SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples.
Import ListNotations.

Lemma bit_calls_preserve_environment : calls_preserve_environment hybrid_bit_impl.
Proof.
  intros fn values before result after [_ [a [rest [_ [_ Write]]]]].
  inversion Write; reflexivity.
Qed.
Lemma caller_invariant : exists pc, subperm pc (wperm caller_world) /\
  hybrid_meaning no_pred parameter_nl (fun _=>0) caller_world storage_invariant pc.
Proof.
  exists (fun a=>a=1); split; [intros a ->; reflexivity|]. split.
  - split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
  - exists 7; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
Qed.
Lemma initial_guard : cevaluates (fun _=>0) caller_world loop_guard 7.
Proof. constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity]. Qed.

(* This applies the actual checked entry/body/backedge, not a postulated
   invariant-preservation property or a termination bound. *)
Theorem all_actual_prefixes_are_safe :
  while_prefix_safe hybrid_bit_impl (fun _=>0) loop_guard one_iteration caller_world /\
  forall count after, while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration count caller_world after ->
    exists pc, subperm pc (wperm after) /\ hybrid_meaning no_pred parameter_nl (fun _=>0) after storage_invariant pc.
Proof.
  eapply (@checked_empty_base_loop_prefixes no_pred parameter_nl hybrid_bit_impl (fun _=>0)
    (fun _ _=>false) no_solver empty_write_updater empty_call_updater hybrid_bit_specs
    0 (fun _=>false) current_cell_plan [(3,Lit 1)] [] caller_world storage_invariant loop_guard one_iteration 0 [] guarded_body_log).
  - exact hybrid_bit_interfaces.
  - exact bit_calls_preserve_environment.
  - apply base_model; reflexivity.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact caller_invariant.
  - exists 7; exact initial_guard.
  - exact complete_body_attempt.
  - exact guarded_body_log_valid.
Qed.

Fixpoint repeat_one count := match count with
  | 0 => caller_world
  | S k => written_world (written_world (repeat_one k) 1 0 2) 1 0 1
  end.
Lemma repeat_one_shape count :
  wenv (repeat_one count) 3=Some 1 /\ wperm (repeat_one count) 1 /\
  wmem (repeat_one count) 1=Some(0,Some(if Nat.eqb count 0 then 7 else 1)).
Proof.
  induction count; [cbn; repeat split; reflexivity|].
  destruct IHcount as [Env [Own Mem]]; cbn; split; [exact Env|].
  split; [exact Own|reflexivity].
Qed.
Lemma repeat_one_step count :
  program_runs hybrid_bit_impl (fun _=>0) (repeat_one count) one_iteration (repeat_one(S count)).
Proof.
  destruct (repeat_one_shape count) as [Env [Own Mem]].
  eapply PR_call with (values:=[1]) (address:=1) (result:=1)
    (middle:=written_world (repeat_one count) 1 0 2).
  - constructor; [constructor; constructor|constructor].
  - exact Env.
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
    econstructor; [exact Own|discriminate|exact Mem].
  - econstructor; [exact Own|discriminate|reflexivity].
Qed.
Lemma prefixes_append_one impl rho guard body count initial before after value :
  while_prefix impl rho guard body count initial before -> cevaluates rho before guard value -> value<>0 ->
  program_runs impl rho before body after -> while_prefix impl rho guard body (S count) initial after.
Proof.
  intros Prefix; induction Prefix; intros Guard Nonzero Run.
  - econstructor; eauto; constructor.
  - econstructor; eauto.
Qed.
Theorem arbitrarily_many_iterations count :
  while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration count caller_world (repeat_one count).
Proof.
  induction count; [constructor|].
  destruct (repeat_one_shape count) as [Env [Own Mem]].
  eapply prefixes_append_one with (value:=if Nat.eqb count 0 then 7 else 1).
  - exact IHcount.
  - constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
  - destruct (Nat.eqb count 0); discriminate.
  - exact (repeat_one_step count).
Qed.
Example zero_return_exits :
  while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration 1 caller_world hybrid_bit_zero_world /\
  cevaluates (fun _=>0) hybrid_bit_zero_world loop_guard 0.
Proof.
  split.
  - econstructor; [exact initial_guard|discriminate|exact iteration_zero|constructor].
  - constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
Qed.
