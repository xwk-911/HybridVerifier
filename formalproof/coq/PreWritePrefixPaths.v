From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
  Expressions BranchCPS ConditionalEval PredicateConsume AssignmentCPS
  HybridEffects DelayedFrameRetention PreWriteReadPrefix.
Import ListNotations.
Set Implicit Arguments.

(* Every input owns its entry state, fresh frontier, retention plan and
   continuation. The concrete world is interpreted separately per input;
   alternative heaps are never combined with separating conjunction. *)
Record prefix_path_task := PrefixPathTask {
  prefix_source : state;
  prefix_fresh : nat;
  prefix_location : nat;
  prefix_tier : retention_origin;
  prefix_resource : resource;
  prefix_effects : list memory_event;
  prefix_retained : list resource;
  prefix_continue : answer -> answer -> list hybrid_vc -> bool * list hybrid_vc
}.
Definition run_prefix_path pred check lhs rhs task log :=
  assignment_prefix_retention check (prefix_source task) lhs rhs (prefix_fresh task) log
    (prefix_location task) (prefix_tier task) pred (prefix_resource task)
    (prefix_effects task) (prefix_retained task) (prefix_continue task).
Definition prefix_path_keeps task := prefix_retention_keeps_log (prefix_continue task).

(* Even a failed input cannot prevent evaluation/collection of later inputs.
   This is the all-required-inputs rule, not selection of one successful path.
   Native pruning of inconsistent inputs still needs its own soundness link. *)
Fixpoint run_prefix_paths pred check lhs rhs tasks log :=
  match tasks with
  | [] => (true,log)
  | task :: rest =>
      let '(ok,local) := run_prefix_path pred check lhs rhs task log in
      let '(more,final) := run_prefix_paths pred check lhs rhs rest local in
      (andb ok more,final)
  end.

Theorem prefix_path_keeps_input_vcs pred check lhs rhs task log vc :
  prefix_path_keeps task -> In vc log ->
  In vc (snd (run_prefix_path pred check lhs rhs task log)).
Proof. apply prefix_retention_keeps_incoming_vcs. Qed.

Theorem prefix_paths_keep_input_vcs pred check lhs rhs tasks log vc :
  Forall prefix_path_keeps tasks -> In vc log ->
  In vc (snd (run_prefix_paths pred check lhs rhs tasks log)).
Proof.
  intro Keep; revert log; induction Keep as [|task rest Head Tail IH]; intros log Member; cbn.
  - exact Member.
  - destruct (run_prefix_path pred check lhs rhs task log) as [ok local] eqn:Run.
    pose proof (@prefix_path_keeps_input_vcs pred check lhs rhs task log vc Head Member) as Local.
    rewrite Run in Local; cbn in Local.
    pose proof (IH local Local) as Final.
    destruct (run_prefix_paths pred check lhs rhs rest local); exact Final.
Qed.

Theorem prefix_paths_member_receipt pred check lhs rhs tasks task log :
  Forall prefix_path_keeps tasks -> In task tasks ->
  exists before ok local,
    run_prefix_path pred check lhs rhs task before = (ok,local) /\
    (forall vc, In vc local -> In vc (snd (run_prefix_paths pred check lhs rhs tasks log))).
Proof.
  intro Keep; revert log; induction Keep as [|head rest Head Tail IH]; intros log Member; [contradiction|].
  cbn; destruct (run_prefix_path pred check lhs rhs head log) as [ok local] eqn:Run.
  destruct Member as [Same|Later].
  - subst head; exists log,ok,local; split; [exact Run|].
    intros vc Here; pose proof (@prefix_paths_keep_input_vcs pred check lhs rhs rest local vc Tail Here) as Final.
    destruct (run_prefix_paths pred check lhs rhs rest local); exact Final.
  - destruct (IH local Later) as (before & success & out & Executed & Included).
    exists before,success,out; split; [exact Executed|].
    destruct (run_prefix_paths pred check lhs rhs rest local); exact Included.
Qed.

Theorem prefix_paths_success_receipt pred check lhs rhs tasks task log final :
  Forall prefix_path_keeps tasks -> In task tasks ->
  run_prefix_paths pred check lhs rhs tasks log = (true,final) ->
  exists before local, run_prefix_path pred check lhs rhs task before = (true,local) /\
    (forall vc, In vc local -> In vc final).
Proof.
  intro Keep; revert log final; induction Keep as [|head rest Head Tail IH];
    intros log final Member Whole; [contradiction|].
  cbn in Whole; destruct (run_prefix_path pred check lhs rhs head log) as [ok local] eqn:Run.
  destruct (run_prefix_paths pred check lhs rhs rest local) as [more finish] eqn:Rest.
  inversion Whole; subst finish; apply andb_true_iff in H0 as [Yes More]; subst ok more.
  destruct Member as [Same|Later].
  - subst head; exists log,local; split; [exact Run|].
    intros vc Here; pose proof (@prefix_paths_keep_input_vcs pred check lhs rhs rest local vc Tail Here) as Final.
    rewrite Rest in Final; exact Final.
  - eapply IH; eauto.
Qed.

Theorem prefix_paths_check_every_input pred nl check lhs rhs tasks log final :
  Forall prefix_path_keeps tasks ->
  run_prefix_paths pred check lhs rhs tasks log = (true,final) -> log_valid pred nl final ->
  Forall (fun task => exists before local,
    run_prefix_path pred check lhs rhs task before = (true,local) /\ log_valid pred nl local) tasks.
Proof.
  intros Keep Run Valid; apply Forall_forall; intros task Member.
  destruct (@prefix_paths_success_receipt pred check lhs rhs tasks task log final Keep Member Run)
    as (before & local & Single & Included).
  exists before,local; split; [exact Single|]. eapply log_valid_subset; eauto.
Qed.

Theorem prefix_paths_member_cut_sound pred nl rho check lhs rhs tasks task log final w :
  Forall prefix_path_keeps tasks -> In task tasks ->
  symcheck_sound check -> models pred nl rho (prefix_source task) w ->
  heap_wf (freeze (prefix_source task)) -> bounded_state (prefix_fresh task) (prefix_source task) ->
  below (prefix_fresh task) (lvalue_vars lhs) -> below (prefix_fresh task) (cexpr_vars rhs) ->
  run_prefix_paths pred check lhs rhs tasks log = (true,final) -> log_valid pred nl final ->
  exists rho' a v,
    agrees_below (prefix_fresh task) rho rho' /\
    bounded_state (next_symbol v) (output_state v) /\
    models pred nl rho' (output_state v) w /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    retention_goal (prefix_tier task) pred rho' (prefix_resource task)
      (prefix_effects task) (prefix_retained task) w.
Proof.
  intros Keep Member Sound Model Wf Bound Lhs Rhs Whole Valid.
  pose proof (@prefix_paths_check_every_input pred nl check lhs rhs tasks log final Keep Whole Valid) as Every.
  apply Forall_forall with (x:=task) in Every; [|exact Member].
  destruct Every as (before & local & Single & Good).
  unfold run_prefix_path in Single.
  destruct (@prefix_retention_sound_cut pred nl rho check (prefix_source task) w lhs rhs
    (prefix_fresh task) before (prefix_location task) (prefix_tier task) (prefix_resource task)
    (prefix_effects task) (prefix_retained task) (prefix_continue task) local
    Sound Model Wf Bound Lhs Rhs ltac:(rewrite Forall_forall in Keep; exact (Keep task Member)) Single Good)
    as (rho' & a & v & done & Agree & Le & Bs & Ba & Bv & M & Hw & Addr & Eval & End & Out & Retain).
  exists rho',a,v; split; [exact Agree|]. split; [exact Bs|].
  split; [exact M|]. split; [exact Addr|]. split; [exact Eval|exact Retain].
Qed.

Theorem prefix_paths_invalid_input_vc_remains_invalid pred nl check lhs rhs tasks log vc :
  Forall prefix_path_keeps tasks -> In vc log -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (run_prefix_paths pred check lhs rhs tasks log)).
Proof.
  intros Keep Member Invalid Valid; apply Invalid.
  apply Forall_forall with (x:=vc) in Valid; [exact Valid|].
  eapply prefix_paths_keep_input_vcs; eauto.
Qed.

Print Assumptions prefix_path_keeps_input_vcs.
Print Assumptions prefix_paths_keep_input_vcs.
Print Assumptions prefix_paths_member_receipt.
Print Assumptions prefix_paths_success_receipt.
Print Assumptions prefix_paths_check_every_input.
Print Assumptions prefix_paths_member_cut_sound.
Print Assumptions prefix_paths_invalid_input_vc_remains_invalid.
