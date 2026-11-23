From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl
  QuantifiedSupport ResourceProduction ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS ConsumeBounds SourceCall ProgramExec
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopEntry LoopControl Havoc HavocExit LoopAfter SourceLoop
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples
  LoopPrefixes LoopPrefixExamples LocalFrame.
Import ListNotations.
Definition tail_program := PAssign 20 (LocalLvalue 3) (CAtom(EValue(Lit 42))) 0.
Definition after_cont next out log := exec_hybrid_program no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 out tail_program next log (fun _=>pass_arm).
Definition complete_loop log := exec_source_loop no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9 (fun _=>false) (fun _=>false) (fun _=>false)
  current_cell_plan hybrid_caller_state storage_invariant loop_guard one_iteration 0 log after_cont.
Example complete_loop_returns_success : fst(complete_loop [])=true.
Proof. reflexivity. Qed.

Definition entry_read := HVC 0 (freeze hybrid_caller_state) (read_access(Lit 1) 0).
Definition entry_cell := HVC 0 (freeze hybrid_caller_state) (cell_goal no_pred(Cell(Lit 1) 0 (Some(Lit 7)))).
Definition entry_formula := HVC 0 (freeze hybrid_caller_state)
  (assertion_goal no_pred (QExists(QAtom(QData(QFree(Lit 1)) 0 (Some(QBound 0)))))).
Definition entry_inv := HVC 0 (freeze hybrid_caller_state) (hybrid_goal no_pred parameter_nl storage_invariant).
Definition entry_log := [entry_cell;entry_cell;entry_formula;entry_inv;entry_read].
Definition exit_pi := [truthy(Unary (fun v=>if Nat.eqb v 0 then 1 else 0)(Sym 2)); sprop_not(sprop_eq(Lit 1)(Lit 0))].
Definition exit_snapshot := Snapshot true [NLAtom 0 [Lit 1]] [Storage(Cell(Lit 1) 0 (Some(Sym 1)))]
  [Storage(Cell(Lit 1) 0 (Some(Sym 2)))] [(3,Lit 1)] exit_pi.
Definition tail_vc := HVC 0 exit_snapshot (cell_goal no_pred(Cell(Lit 1) 0 None)).
Definition source_frame := HVC 0(freeze loop_base)(local_frame_goal no_pred parameter_nl loop_base storage_invariant).
Definition checked_body_log := guarded_body_log++[source_frame].
Lemma source_frame_valid : vc_valid no_pred parameter_nl source_frame.
Proof. apply local_frame_empty_valid; reflexivity. Qed.
Lemma checked_body_log_valid : log_valid no_pred parameter_nl checked_body_log.
Proof. apply Forall_app; split; [exact guarded_body_log_valid|constructor; [exact source_frame_valid|constructor]]. Qed.
Definition whole_log := [tail_vc;tail_vc]++entry_log++checked_body_log.
Example actual_source_loop_log : complete_loop []=(true,whole_log).
Proof. reflexivity. Qed.
Lemma entry_cell_valid : vc_valid no_pred parameter_nl entry_cell.
Proof.
  intros rho w Model; exact (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_caller_state) w
    (Storage(Cell(Lit 1) 0 (Some(Lit 7)))) Model ltac:(left; left; reflexivity)).
Qed.
Lemma entry_log_valid : log_valid no_pred parameter_nl entry_log.
Proof.
  constructor; [exact entry_cell_valid|]. constructor; [exact entry_cell_valid|].
  constructor.
  - intros rho w Model; destruct (entry_cell_valid rho w Model) as [p [Sub Stored]].
    exists p; split; [exact Sub|exists 7; exact Stored].
  - constructor.
    + intros rho w Model; pose proof (entry_cell_valid rho w Model) as [p [Sub Stored]].
      pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Lit 7))) (entry_cell_valid rho w Model)) as [Own [N Value]].
      exists p; split; [exact Sub|]. split; [split; [exact Own|split; [exact N|exists 7; exact Value]]|exists 7; exact Stored].
    + constructor; [|constructor]. intros rho w Model.
      pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Lit 7))) (entry_cell_valid rho w Model)) as [Own [N Value]].
      split; [exact Own|]. split; [exact N|exists 7; exact Value].
Qed.
Lemma tail_vc_valid : vc_valid no_pred parameter_nl tail_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred parameter_nl rho exit_snapshot w
    (Storage(Cell(Lit 1) 0 (Some(Sym 1)))) Model ltac:(left; left; reflexivity)) as [p [Sub Stored]].
  exists p; split; [exact Sub|apply initialized_implies_permission with (v:=rho 1); exact Stored].
Qed.
Theorem whole_log_valid : log_valid no_pred parameter_nl whole_log.
Proof.
  constructor; [exact tail_vc_valid|]. constructor; [exact tail_vc_valid|].
  apply Forall_app; split; [exact entry_log_valid|exact checked_body_log_valid].
Qed.

Definition exit_base := State(Snapshot true [] [] [] [(3,Lit 1)] []) [].
Example actual_exit_attempt log :
  source_loop_after no_pred parameter_nl (fun _ _=>false) no_solver (fun _=>false) (fun _=>false) current_cell_plan
    hybrid_caller_state storage_invariant loop_guard 0 log after_cont =
  produce_exit_guarded no_solver exit_base storage_invariant loop_guard 1 (entry_log++log) after_cont.
Proof. reflexivity. Qed.
Example actual_exit_reconstruction :
  produce_exit_guarded no_solver exit_base storage_invariant loop_guard 1 (entry_log++checked_body_log) after_cont =
    (true,whole_log).
Proof. reflexivity. Qed.
Lemma prefix_environment count after :
  while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration count caller_world after ->
  wenv after 3=Some 1.
Proof.
  intro Prefix.
  assert (wenv after=wenv caller_world) as Env.
  { induction Prefix; [reflexivity|]. rewrite IHPrefix.
    eapply body_preserves_environment; [exact bit_calls_preserve_environment|exact H1]. }
  rewrite Env; reflexivity.
Qed.
Lemma exit_base_model after : wenv after 3=Some 1 -> models no_pred parameter_nl (fun _=>0) exit_base after.
Proof.
  intro Env; split; [exists (fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [constructor; [exact Env|constructor]|]. split; constructor.
Qed.
Theorem every_actual_exit_reaches_the_tail count after :
  while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration count caller_world after ->
  cevaluates (fun _=>0) after loop_guard 0 ->
  program_post no_pred parameter_nl (fun _=>0) 1 after after_cont.
Proof.
  intros Prefix Guard.
  destruct (proj2 all_actual_prefixes_are_safe count after Prefix) as [pc [Sub Inv]].
  eapply (@produce_exit_guarded_sound no_pred parameter_nl (fun _=>0) no_solver exit_base after storage_invariant loop_guard
    1 (fun _=>False) pc (entry_log++checked_body_log) after_cont whole_log).
  - exact no_solver_sound.
  - apply exit_base_model; exact (prefix_environment count after Prefix).
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exact Inv.
  - exact Sub.
  - intros a H F; contradiction.
  - exact Guard.
  - intros next out ll v H; apply exec_hybrid_program_keeps_log; [intros n st l vc Member; exact Member|exact H].
  - exact actual_exit_reconstruction.
  - exact whole_log_valid.
Qed.
Theorem every_actual_exit_has_a_safe_tail count after :
  while_prefix hybrid_bit_impl (fun _=>0) loop_guard one_iteration count caller_world after ->
  cevaluates (fun _=>0) after loop_guard 0 ->
  program_result no_pred parameter_nl hybrid_bit_impl (fun _=>0) after 1 tail_program (fun _=>pass_arm).
Proof.
  intros Prefix Guard.
  destruct (every_actual_exit_reaches_the_tail count after Prefix Guard) as [rho1 [next [out [ll [lf [A [Le [M [W [B [Run [Vl Vf]]]]]]]]]]]].
  apply (@hybrid_result_rebase hybrid_bit_specs no_pred parameter_nl hybrid_bit_impl (fun _=>0) rho1 after 1 next tail_program
    (fun _=>pass_arm) A Le ltac:(intros x H; contradiction)).
  eapply (@exec_hybrid_program_sound tail_program no_pred parameter_nl hybrid_bit_impl (fun _ _=>false) no_solver
    empty_write_updater empty_call_updater hybrid_bit_specs 0 out after rho1 next ll (fun _=>pass_arm) lf).
  - exact hybrid_bit_interfaces.
  - exact M.
  - exact W.
  - exact B.
  - intros x H; contradiction.
  - intros n st l vc Member; exact Member.
  - exact Run.
  - exact Vf.
Qed.

Lemma zero_exit_model : snapshot_models no_pred parameter_nl (fun _=>0) exit_snapshot hybrid_bit_zero_world.
Proof.
  split.
  - exists (fun a=>a=1); split; [intros a ->; reflexivity|].
    exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split.
    + constructor; [|constructor]. exists (fun a=>a=1); split; [intros a ->; reflexivity|].
      split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [constructor; [reflexivity|constructor]|]. split.
      * constructor; [discriminate|]. constructor; [discriminate|constructor].
      * constructor; [|constructor]. split; [reflexivity|]. split; [discriminate|exists 0; reflexivity].
Qed.
Definition bad_tail next out log := exec_hybrid_program no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 out
  (PAssign 20 (DerefLvalue(CAtom(EValue(Lit 0)))) (CAtom(EValue(Lit 42))) 0) next log (fun _=>pass_arm).
Definition bad_loop := exec_source_loop no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9 (fun _=>false) (fun _=>false) (fun _=>false)
  current_cell_plan hybrid_caller_state storage_invariant loop_guard one_iteration 0 [] bad_tail.
Example bad_tail_can_return_symbolic_success : fst bad_loop=true.
Proof. reflexivity. Qed.
Definition bad_tail_vc := HVC 0 exit_snapshot (cell_goal no_pred(Cell(Lit 0) 0 None)).
Example actual_bad_loop_log : bad_loop=(true,[bad_tail_vc;bad_tail_vc]++entry_log++checked_body_log).
Proof. reflexivity. Qed.
Theorem bad_tail_is_rejected_by_the_full_log : ~log_valid no_pred parameter_nl (snd bad_loop).
Proof.
  rewrite actual_bad_loop_log; intro Valid.
  pose proof (@Forall_inv hybrid_vc (vc_valid no_pred parameter_nl) bad_tail_vc (bad_tail_vc::entry_log++checked_body_log) Valid) as First.
  destruct (First (fun _=>0) hybrid_bit_zero_world zero_exit_model) as [p [Sub [Nonzero Rest]]].
  apply Nonzero; reflexivity.
Qed.
Definition failed_loop_body := PAssign 30 (LocalLvalue 99) (CAtom(EValue(Lit 1))) 0.
Definition recovery_loop guard := exec_source_loop no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9 (fun _=>false) (fun _=>false) (fun _=>false)
  current_cell_plan hybrid_caller_state storage_invariant guard failed_loop_body 0 [] (fun _=>pass_arm).
Definition recovery_obligation guard := HVC 9 (freeze hybrid_caller_state) (loop_exit_goal guard).
Example false_guard_has_an_actual_recovery :
  recovery_loop (CAtom(EValue(Lit 0)))=
  (true,recovery_obligation (CAtom(EValue(Lit 0))) :: [entry_cell;entry_cell;entry_formula;entry_inv;source_frame]).
Proof. reflexivity. Qed.
Lemma recovery_consumption_valid : log_valid no_pred parameter_nl [entry_cell;entry_cell;entry_formula;entry_inv;source_frame].
Proof.
  assert(log_valid no_pred parameter_nl(entry_log++[source_frame]))as All.
  { apply Forall_app; split; [exact entry_log_valid|constructor; [exact source_frame_valid|constructor]]. }
  eapply valid_sublog; [|exact All]. intros vc H; cbn in H |- *; tauto.
Qed.
Theorem false_guard_recovery_log_valid : log_valid no_pred parameter_nl (snd(recovery_loop(CAtom(EValue(Lit 0))))).
Proof.
  rewrite false_guard_has_an_actual_recovery; cbn; constructor; [|exact recovery_consumption_valid].
  intros rho w Model; constructor; constructor.
Qed.
Example true_guard_also_returns_symbolic_success : fst(recovery_loop(CAtom(EValue(Lit 1))))=true.
Proof. reflexivity. Qed.
Example true_guard_recovery_log :
  recovery_loop (CAtom(EValue(Lit 1)))=
  (true,recovery_obligation (CAtom(EValue(Lit 1))) :: [entry_cell;entry_cell;entry_formula;entry_inv;source_frame]).
Proof. reflexivity. Qed.
Theorem reachable_failed_body_is_rejected : ~log_valid no_pred parameter_nl (snd(recovery_loop(CAtom(EValue(Lit 1))))).
Proof.
  rewrite true_guard_recovery_log; intro Valid.
  pose proof (@Forall_inv hybrid_vc (vc_valid no_pred parameter_nl) (recovery_obligation(CAtom(EValue(Lit 1))))
    [entry_cell;entry_cell;entry_formula;entry_inv;source_frame] Valid) as First.
  pose proof (First (fun _=>0) caller_world hybrid_caller_model) as Zero.
  assert (cevaluates (fun _=>0) caller_world (CAtom(EValue(Lit 1))) 1) as One by (constructor; constructor).
  pose proof (@cevaluates_deterministic (fun _=>0) caller_world (CAtom(EValue(Lit 1))) 1 One 0 Zero); discriminate.
Qed.

Lemma current_cell_plan_scoped : selector_scoped current_cell_plan.
Proof.
  intros s args n Bs Ba; unfold current_cell_plan.
  destruct (h(freeze s)) as [|r rest] eqn:Hheap; [intros x H; contradiction|].
  destruct r as [[a T [v|]]|id ts]; try (intros x H; contradiction).
  intros x H; cbn in H; rewrite app_nil_r in H.
  apply (bound_h Bs); rewrite Hheap; cbn; apply in_or_app; left.
  apply in_or_app; right; exact H.
Qed.
