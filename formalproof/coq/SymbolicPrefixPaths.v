From Coq Require Import List Bool.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes
  Expressions BranchCPS ConditionalEval PredicateConsume AssignmentCPS
  MemoryFrame HybridEffects DelayedFrameRetention PreWriteReadPrefix SymbolicFrameRetention.
Import ListNotations.
Set Implicit Arguments.

(* Plans are selected from actual CPS answers, including newly read symbols.
   The current write is always recorded at the actual address answer; only
   the cumulative LATER effects are supplied by suffix. The VC's antecedent
   is the operand cut, never a post-write state or generated post NL. *)
Definition symbolic_prefix_vc loc origin pred candidate suffix retained a v :=
  symbolic_retention_vc loc (freeze (output_state v)) origin pred (candidate a v)
    (assignment_symbolic_effects (output_value a) (suffix a v)) (retained a v).

Definition assignment_symbolic_prefix check s lhs rhs n log loc origin pred candidate suffix retained
    (K : answer -> answer -> list hybrid_vc -> bool * list hybrid_vc) :=
  assignment_read_prefix check s lhs rhs n log (fun a v =>
    K a v (symbolic_prefix_vc loc origin pred candidate suffix retained a v :: output_log v)).

Theorem symbolic_prefix_has_actual_cut loc origin pred candidate suffix retained a v :
  antecedent (symbolic_prefix_vc loc origin pred candidate suffix retained a v) =
  freeze (output_state v).
Proof. reflexivity. Qed.

Theorem symbolic_prefix_keeps_input_vcs check s lhs rhs n log loc origin pred candidate suffix retained K vc :
  prefix_retention_keeps_log K -> In vc log ->
  In vc (snd (assignment_symbolic_prefix check s lhs rhs n log loc origin pred candidate suffix retained K)).
Proof.
  intros Keep Member; unfold assignment_symbolic_prefix.
  apply assignment_read_prefix_keeps_log; [|exact Member].
  intros a v u InLog; apply Keep; cbn; auto.
Qed.

Theorem symbolic_prefix_actual_cut_sound pred nl rho check s w lhs rhs n log loc origin candidate suffix retained K final :
  symcheck_sound check -> models pred nl rho s w -> heap_wf (freeze s) ->
  bounded_state n s -> below n (lvalue_vars lhs) -> below n (cexpr_vars rhs) ->
  prefix_retention_keeps_log K ->
  assignment_symbolic_prefix check s lhs rhs n log loc origin pred candidate suffix retained K = (true,final) ->
  log_valid pred nl final ->
  exists rho' a v local_final,
    agrees_below n rho rho' /\ n <= next_symbol v /\
    bounded_state (next_symbol v) (output_state v) /\
    below (next_symbol v) (term_vars (output_value a)) /\
    below (next_symbol v) (term_vars (output_value v)) /\
    models pred nl rho' (output_state v) w /\ heap_wf (freeze (output_state v)) /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    K a v (symbolic_prefix_vc loc origin pred candidate suffix retained a v :: output_log v) = (true,local_final) /\
    log_valid pred nl local_final /\
    retention_goal origin pred rho' (candidate a v)
      (assignment_symbolic_effects (output_value a) (suffix a v) rho') (retained a v) w.
Proof.
  intros Sound Model Wf Bound Lhs Rhs Keep Run Valid.
  unfold assignment_symbolic_prefix in Run.
  assert (prefix_keeps_log (fun a v => K a v
    (symbolic_prefix_vc loc origin pred candidate suffix retained a v :: output_log v))) as Keep1.
  { intros a v vc Member; apply Keep; cbn; auto. }
  destruct (@assignment_read_prefix_sound pred nl rho check s w lhs rhs n log _ final
    Sound Model Wf Bound Lhs Rhs Keep1 Run Valid)
    as (rho' & a & v & done & Agree & Le & Bs & Ba & Bv & M & Hw & Addr & Eval & End & Good).
  exists rho',a,v,done.
  split; [exact Agree|]. split; [exact Le|]. split; [exact Bs|].
  split; [exact Ba|]. split; [exact Bv|]. split; [exact M|].
  split; [exact Hw|]. split; [exact Addr|]. split; [exact Eval|].
  split; [exact End|]. split; [exact Good|].
  assert (In (symbolic_prefix_vc loc origin pred candidate suffix retained a v) done) as Member.
  { pose proof (Keep a v (symbolic_prefix_vc loc origin pred candidate suffix retained a v :: output_log v)
      (symbolic_prefix_vc loc origin pred candidate suffix retained a v)
      (or_introl eq_refl)) as InFinal; rewrite End in InFinal; exact InFinal. }
  apply Forall_forall with (x:=symbolic_prefix_vc loc origin pred candidate suffix retained a v) in Good;
    [exact (Good rho' w M)|exact Member].
Qed.

(* The collector threads complete logs and ANDs every input result. An early
   failure still runs the rest. These lemmas are about required alternatives,
   not permission to prune an input or combine its heap with another input. *)
Fixpoint collect_required_inputs {T : Type}
    (run : T -> list hybrid_vc -> bool * list hybrid_vc) tasks log :=
  match tasks with
  | [] => (true,log)
  | task :: rest =>
      let '(ok,local) := run task log in
      let '(more,final) := collect_required_inputs run rest local in
      (andb ok more,final)
  end.
Definition required_input_keeps {T : Type}
    (run : T -> list hybrid_vc -> bool * list hybrid_vc) (task : T) :=
  forall log vc, In vc log -> In vc (snd (run task log)).

Theorem required_inputs_keep_vcs T run (tasks : list T) log vc :
  Forall (required_input_keeps run) tasks -> In vc log ->
  In vc (snd (collect_required_inputs run tasks log)).
Proof.
  intro Keep; revert log; induction Keep as [|task rest Head Tail IH]; intros log Member; cbn.
  - exact Member.
  - destruct (run task log) as [ok local] eqn:Run.
    pose proof (Head log vc Member) as Local; rewrite Run in Local; cbn in Local.
    pose proof (IH local Local) as Final.
    destruct (collect_required_inputs run rest local); exact Final.
Qed.

Theorem required_inputs_member_receipt T run (tasks : list T) task log :
  Forall (required_input_keeps run) tasks -> In task tasks ->
  exists before ok local, run task before = (ok,local) /\
    (forall vc, In vc local -> In vc (snd (collect_required_inputs run tasks log))).
Proof.
  intro Keep; revert log; induction Keep as [|head rest Head Tail IH]; intros log Member; [contradiction|].
  cbn; destruct (run head log) as [ok local] eqn:Run.
  destruct Member as [Same|Later].
  - subst head; exists log,ok,local; split; [exact Run|].
    intros vc Here; pose proof (@required_inputs_keep_vcs T run rest local vc Tail Here) as Final.
    destruct (collect_required_inputs run rest local); exact Final.
  - destruct (IH local Later) as (before & success & out & Executed & Included).
    exists before,success,out; split; [exact Executed|].
    destruct (collect_required_inputs run rest local); exact Included.
Qed.

Theorem required_inputs_success_receipt T run (tasks : list T) task log final :
  Forall (required_input_keeps run) tasks -> In task tasks ->
  collect_required_inputs run tasks log = (true,final) ->
  exists before local, run task before = (true,local) /\
    (forall vc, In vc local -> In vc final).
Proof.
  intro Keep; revert log final; induction Keep as [|head rest Head Tail IH];
    intros log final Member Whole; [contradiction|].
  cbn in Whole; destruct (run head log) as [ok local] eqn:Run.
  destruct (collect_required_inputs run rest local) as [more finish] eqn:Rest.
  inversion Whole; subst finish; apply andb_true_iff in H0 as [Yes More]; subst ok more.
  destruct Member as [Same|Later].
  - subst head; exists log,local; split; [exact Run|].
    intros vc Here; pose proof (@required_inputs_keep_vcs T run rest local vc Tail Here) as Final.
    rewrite Rest in Final; exact Final.
  - eapply IH; eauto.
Qed.

Record symbolic_prefix_task := SymbolicPrefixTask {
  symbolic_prefix_source : state;
  symbolic_prefix_fresh : nat;
  symbolic_prefix_location : nat;
  symbolic_prefix_tier : retention_origin;
  symbolic_prefix_candidate : answer -> answer -> resource;
  symbolic_prefix_suffix : answer -> answer -> symbolic_effect_trace;
  symbolic_prefix_retained : answer -> answer -> list resource;
  symbolic_prefix_continue : answer -> answer -> list hybrid_vc -> bool * list hybrid_vc
}.
Definition run_symbolic_prefix_task pred check lhs rhs task log :=
  assignment_symbolic_prefix check (symbolic_prefix_source task) lhs rhs
    (symbolic_prefix_fresh task) log (symbolic_prefix_location task)
    (symbolic_prefix_tier task) pred (symbolic_prefix_candidate task)
    (symbolic_prefix_suffix task) (symbolic_prefix_retained task) (symbolic_prefix_continue task).
Definition symbolic_prefix_task_keeps task :=
  prefix_retention_keeps_log (symbolic_prefix_continue task).
Definition run_symbolic_prefix_tasks pred check lhs rhs :=
  collect_required_inputs (run_symbolic_prefix_task pred check lhs rhs).

Lemma symbolic_tasks_keep pred check lhs rhs tasks :
  Forall symbolic_prefix_task_keeps tasks ->
  Forall (required_input_keeps (run_symbolic_prefix_task pred check lhs rhs)) tasks.
Proof.
  rewrite !Forall_forall; intros Keep task Member log vc Here.
  apply symbolic_prefix_keeps_input_vcs; [exact (Keep task Member)|exact Here].
Qed.

Theorem symbolic_tasks_every_input_checked pred nl check lhs rhs tasks log final :
  Forall symbolic_prefix_task_keeps tasks ->
  run_symbolic_prefix_tasks pred check lhs rhs tasks log = (true,final) -> log_valid pred nl final ->
  Forall (fun task => exists before local,
    run_symbolic_prefix_task pred check lhs rhs task before = (true,local) /\ log_valid pred nl local) tasks.
Proof.
  intros Keep Whole Valid; apply Forall_forall; intros task Member.
  destruct (@required_inputs_success_receipt symbolic_prefix_task
    (run_symbolic_prefix_task pred check lhs rhs) tasks task log final
    (symbolic_tasks_keep pred check lhs rhs Keep) Member Whole)
    as (before & local & Single & Included).
  exists before,local; split; [exact Single|]. eapply log_valid_subset; eauto.
Qed.

Theorem symbolic_tasks_member_actual_cut pred nl rho check lhs rhs tasks task log final w :
  Forall symbolic_prefix_task_keeps tasks -> In task tasks ->
  symcheck_sound check -> models pred nl rho (symbolic_prefix_source task) w ->
  heap_wf (freeze (symbolic_prefix_source task)) ->
  bounded_state (symbolic_prefix_fresh task) (symbolic_prefix_source task) ->
  below (symbolic_prefix_fresh task) (lvalue_vars lhs) ->
  below (symbolic_prefix_fresh task) (cexpr_vars rhs) ->
  run_symbolic_prefix_tasks pred check lhs rhs tasks log = (true,final) -> log_valid pred nl final ->
  exists rho' a v,
    agrees_below (symbolic_prefix_fresh task) rho rho' /\
    models pred nl rho' (output_state v) w /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    retention_goal (symbolic_prefix_tier task) pred rho' (symbolic_prefix_candidate task a v)
      (assignment_symbolic_effects (output_value a) (symbolic_prefix_suffix task a v) rho')
      (symbolic_prefix_retained task a v) w.
Proof.
  intros Keep Member Sound Model Wf Bound Lhs Rhs Whole Valid.
  pose proof (@symbolic_tasks_every_input_checked pred nl check lhs rhs tasks log final Keep Whole Valid) as Every.
  apply Forall_forall with (x:=task) in Every; [|exact Member].
  destruct Every as (before & local & Single & Good).
  unfold run_symbolic_prefix_task in Single.
  destruct (@symbolic_prefix_actual_cut_sound pred nl rho check (symbolic_prefix_source task) w lhs rhs
    (symbolic_prefix_fresh task) before (symbolic_prefix_location task) (symbolic_prefix_tier task)
    (symbolic_prefix_candidate task) (symbolic_prefix_suffix task) (symbolic_prefix_retained task)
    (symbolic_prefix_continue task) local Sound Model Wf Bound Lhs Rhs
    ltac:(rewrite Forall_forall in Keep; exact (Keep task Member)) Single Good)
    as (rho' & a & v & done & Agree & Le & Bs & Ba & Bv & M & Hw & Addr & Eval & End & Out & Retain).
  exists rho',a,v; split; [exact Agree|]. split; [exact M|].
  split; [exact Addr|]. split; [exact Eval|exact Retain].
Qed.

Theorem symbolic_tasks_invalid_input_vc_remains_invalid pred nl check lhs rhs tasks log vc :
  Forall symbolic_prefix_task_keeps tasks -> In vc log -> ~ vc_valid pred nl vc ->
  ~ log_valid pred nl (snd (run_symbolic_prefix_tasks pred check lhs rhs tasks log)).
Proof.
  intros Keep Member Invalid Valid; apply Invalid.
  apply Forall_forall with (x:=vc) in Valid; [exact Valid|].
  apply required_inputs_keep_vcs; [apply symbolic_tasks_keep; exact Keep|exact Member].
Qed.

(* End-to-end use of the member receipt: valid collected VCs produce the
   SAME cut valuation for actual reads, current write, later effects and
   restoration. No separate retention premise is granted to the caller. *)
Theorem symbolic_tasks_member_restoration pred nl rho check lhs rhs tasks task log final w :
  Forall symbolic_prefix_task_keeps tasks -> In task tasks ->
  predicates_local pred -> symcheck_sound check ->
  models pred nl rho (symbolic_prefix_source task) w ->
  heap_wf (freeze (symbolic_prefix_source task)) ->
  bounded_state (symbolic_prefix_fresh task) (symbolic_prefix_source task) ->
  below (symbolic_prefix_fresh task) (lvalue_vars lhs) ->
  below (symbolic_prefix_fresh task) (cexpr_vars rhs) ->
  run_symbolic_prefix_tasks pred check lhs rhs tasks log = (true,final) -> log_valid pred nl final ->
  exists rho' a v,
    agrees_below (symbolic_prefix_fresh task) rho rho' /\
    models pred nl rho' (output_state v) w /\
    addresses rho w lhs (denote rho' (output_value a)) /\
    cevaluates rho w rhs (denote rho' (output_value v)) /\
    (forall T middle after current,
      concrete_write w (denote rho' (output_value a)) T (denote rho' (output_value v)) middle ->
      traced_frame (symbolic_prefix_suffix task a v rho') middle after ->
      symbolic_prefix_retained task a v = h (freeze current) ->
      symbolic_models pred rho' (freeze current) after ->
      symbolic_models pred rho'
        (freeze (restore_retained (symbolic_prefix_tier task) (symbolic_prefix_candidate task a v) current)) after).
Proof.
  intros Keep Member Local Sound Model Wf Bound Lhs Rhs Whole Valid.
  destruct (@symbolic_tasks_member_actual_cut pred nl rho check lhs rhs tasks task log final w
    Keep Member Sound Model Wf Bound Lhs Rhs Whole Valid)
    as (rho' & a & v & Agree & Cut & Addr & Eval & Goal).
  exists rho',a,v; split; [exact Agree|]. split; [exact Cut|].
  split; [exact Addr|]. split; [exact Eval|].
  intros T middle after current Write Tail Retained Current.
  eapply symbolic_retention_after_actual_assignment;
    [exact Local|exact Write|exact Tail| |exact Current].
  rewrite <- Retained; exact Goal.
Qed.

Print Assumptions symbolic_prefix_has_actual_cut.
Print Assumptions symbolic_prefix_keeps_input_vcs.
Print Assumptions symbolic_prefix_actual_cut_sound.
Print Assumptions required_inputs_keep_vcs.
Print Assumptions required_inputs_member_receipt.
Print Assumptions required_inputs_success_receipt.
Print Assumptions symbolic_tasks_keep.
Print Assumptions symbolic_tasks_every_input_checked.
Print Assumptions symbolic_tasks_member_actual_cut.
Print Assumptions symbolic_tasks_invalid_input_vc_remains_invalid.
Print Assumptions symbolic_tasks_member_restoration.
