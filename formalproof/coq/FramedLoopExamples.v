From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedSupport QuantifiedControl
  ResourceProduction ProductionBinders MemoryFrame WriteCPS AssignmentCPS ReturnCall ProgramExec HybridContracts HybridProgram
  GuardedInvariant LoopBackedge LoopEntry LocalFrame LoopPrefixes Havoc HybridEffects HybridHavoc HybridLoopEffects SourceCall SourceLoop FramedLoopPrefixes
  SourceExamples HybridContractsExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples.
Import ListNotations.
Definition local_invariant := WithNL(NLAtom 0[Lit 1])QEmp.
Definition local_guard := CAtom(ELocal 3 0).
Definition local_body := PAssign 9(LocalLvalue 3)(CAtom(EValue(Lit 0)))0.
Definition local_seed := State(Snapshot false[][Storage(Cell(Lit 1)0(Some(Sym 0)))][ ][(3,Lit 1)][])[].
Example actual_local_seed : loop_seed(fun _=>true)(fun _=>true)hybrid_caller_state 0=(local_seed,1).
Proof. reflexivity. Qed.
Definition local_attempt := check_framed_body no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  hybrid_bit_specs 0(fun _=>false)choose_atom local_seed local_invariant local_guard local_body 1[].
Example local_attempt_succeeds : fst local_attempt=true.
Proof. reflexivity. Qed.

Definition computed_log := Eval cbv in (snd local_attempt).
Lemma stored_read rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) -> read_access(Lit 1)0 rho w.
Proof.
  intros Model Member.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as R.
  pose proof(@storage_holds_cell no_pred rho w(Cell(Lit 1)0(Some v))R)as[Own[N Val]].
  split; [exact Own|]. split; [exact N|exists(denote rho v); exact Val].
Qed.
Lemma stored_write rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) -> holds_in(undef_data_at 1 0)w.
Proof.
  intros Model Member.
  destruct(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub R]].
  exists p; split; [exact Sub|]. exact(@initialized_implies_permission 1 0(denote rho v)(wmem w)p R).
Qed.
Lemma local_log_valid : log_valid no_pred parameter_nl computed_log.
Proof.
  unfold log_valid; constructor.
  - intros rho w Model; exists(fun _=>False); split; intros a F; contradiction.
  - constructor.
    + intros rho w Model; exists(fun _=>False); split; intros a F; contradiction.
    + constructor.
      * intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]. split.
        -- eapply stored_read; [exact Model|left; reflexivity].
        -- intros a F; contradiction.
      * constructor.
        -- intros rho w Model; eapply stored_read; [exact Model|left; reflexivity].
        -- constructor.
           ++ intros rho w Model; eapply stored_write; [exact Model|left; reflexivity].
           ++ constructor.
              ** intros rho w Model; eapply stored_write; [exact Model|left; reflexivity].
              ** constructor; [|constructor].
                 intros rho w Model pc po Sub [NL Emp] Heap a C O; exact(Emp a C).
Qed.
Example computed_log_is_actual : snd local_attempt=computed_log.
Proof. reflexivity. Qed.
Example generated_vc_count : length computed_log=7.
Proof. reflexivity. Qed.

Lemma local_initial_invariant : exists pc,subperm pc(wperm caller_world) /\
  hybrid_meaning no_pred parameter_nl(fun _=>0)caller_world local_invariant pc.
Proof.
  exists(fun _=>False); split; [intros a F; contradiction|]. split.
  - split; [reflexivity|]. split; [discriminate|exists 7; reflexivity].
  - intros a F; contradiction.
Qed.
Lemma local_initial_guard : cevaluates(fun _=>0)caller_world local_guard 7.
Proof. constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Theorem retained_local_all_prefixes :
  while_prefix_safe hybrid_bit_impl(fun _=>0)local_guard local_body caller_world /\
  forall count after,while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning no_pred parameter_nl(fun _=>0)after local_invariant pc) /\
    exists events,hybrid_effect_prefix no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
      local_guard local_body count caller_world after events.
Proof.
  eapply(@checked_framed_loop_prefixes no_pred parameter_nl hybrid_bit_impl(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0
    (fun _=>true)(fun _=>false)(fun _=>true)choose_atom hybrid_caller_state caller_world
    local_invariant local_guard local_body 0[]computed_log).
  - exact hybrid_bit_interfaces.
  - exact hybrid_caller_model.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact local_initial_invariant.
  - exists 7; exact local_initial_guard.
  - intros count reached events Prefix; apply selected_storage_write_scope.
    + eapply writes_only_prefix_effects with(body:=local_body); [reflexivity|exact Prefix].
    + intros r [E|F]; [subst r; eexists; split; reflexivity|contradiction].
  - rewrite actual_local_seed; reflexivity.
  - exact local_log_valid.
Qed.
Definition local_after := written_world caller_world 1 0 0.
Lemma local_body_runs : program_runs hybrid_bit_impl(fun _=>0)caller_world local_body local_after.
Proof.
  constructor; exists 1,0; split; [constructor; reflexivity|]. split; [constructor; constructor|].
  econstructor; [reflexivity|discriminate|reflexivity].
Qed.
Lemma local_one_iteration : while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body 1 caller_world local_after.
Proof. econstructor; [exact local_initial_guard|discriminate|exact local_body_runs|constructor]. Qed.
Example retained_local_really_changes : wmem caller_world 1=Some(0,Some 7) /\ wmem local_after 1=Some(0,Some 0).
Proof. split; reflexivity. Qed.
Example local_after_guard_false : cevaluates(fun _=>0)local_after local_guard 0.
Proof. constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity]. Qed.
Theorem local_exit_invariant : exists pc,subperm pc(wperm local_after) /\
  hybrid_meaning no_pred parameter_nl(fun _=>0)local_after local_invariant pc.
Proof. exact(proj1(proj2 retained_local_all_prefixes 1 local_after local_one_iteration)). Qed.

Definition local_entry_emp := HVC 0(freeze hybrid_caller_state)(fun _ w=>holds_in emp w).
Definition local_entry_nl := HVC 0(freeze hybrid_caller_state)(hybrid_goal no_pred parameter_nl local_invariant).
Definition local_entry_read := HVC 0(freeze hybrid_caller_state)(read_access(Lit 1)0).
Definition local_entry_log := [local_entry_emp;local_entry_emp;local_entry_nl;local_entry_read].
Definition complete_local_loop := exec_source_loop no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9(fun _=>true)(fun _=>false)(fun _=>true)choose_atom
  hybrid_caller_state local_invariant local_guard local_body 0[](fun _=>pass_arm).
Example complete_local_loop_log : complete_local_loop=(true,local_entry_log++computed_log).
Proof. vm_compute; reflexivity. Qed.
Lemma local_entry_log_valid : log_valid no_pred parameter_nl local_entry_log.
Proof.
  constructor.
  - intros rho w Model; exists(fun _=>False); split; intros a F; contradiction.
  - constructor.
    + intros rho w Model; exists(fun _=>False); split; intros a F; contradiction.
    + constructor.
      * intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]. split.
        -- eapply stored_read; [exact Model|left; reflexivity].
        -- intros a F; contradiction.
      * constructor; [|constructor]. intros rho w Model; eapply stored_read; [exact Model|left; reflexivity].
Qed.
Example complete_local_loop_valid : log_valid no_pred parameter_nl(snd complete_local_loop).
Proof. rewrite complete_local_loop_log; apply Forall_app; split; [exact local_entry_log_valid|exact local_log_valid]. Qed.
Local Opaque exec_source_loop.
Theorem complete_local_loop_prefixes :
  while_prefix_safe hybrid_bit_impl(fun _=>0)local_guard local_body caller_world /\
  forall count after,while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning no_pred parameter_nl(fun _=>0)after local_invariant pc) /\
    exists events,hybrid_effect_prefix no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
      local_guard local_body count caller_world after events.
Proof.
  eapply(@source_loop_prefix_sound no_pred parameter_nl hybrid_bit_impl(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0 9
    (fun _=>true)(fun _=>false)(fun _=>true)choose_atom hybrid_caller_state caller_world
    local_invariant local_guard local_body 0[](fun _=>pass_arm)(local_entry_log++computed_log)).
  - exact hybrid_bit_interfaces.
  - exact choose_atom_scoped.
  - exact hybrid_caller_model.
  - split; [repeat constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intro next; apply pass_arm_preserves.
  - intros count reached events Prefix; apply selected_storage_write_scope.
    + eapply writes_only_prefix_effects with(body:=local_body); [reflexivity|exact Prefix].
    + intros r [E|F]; [subst r; eexists; split; reflexivity|contradiction].
  - exact complete_local_loop_log.
  - apply Forall_app; split; [exact local_entry_log_valid|exact local_log_valid].
Qed.

Example old_fresh_value_cannot_be_reused :
  ~models no_pred parameter_nl(fun _=>7)local_seed local_after.
Proof.
  intro Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl(fun _=>7)(freeze local_seed)local_after
    (Storage(Cell(Lit 1)0(Some(Sym 0))))Model ltac:(left; left; reflexivity))as R.
  pose proof(@storage_holds_cell no_pred(fun _=>7)local_after(Cell(Lit 1)0(Some(Sym 0)))R)as[Own[N Val]].
  discriminate.
Qed.
Example omitting_havoc_fails_scope : ~traced_heap_scope(fun _=>false)no_pred(fun _=>0)caller_world
  [Wrote 1](h(freeze hybrid_caller_state)).
Proof.
  intro Scope.
  specialize(Scope private_cell(or_introl eq_refl)); cbn in Scope.
  assert(resource_meaning no_pred(fun _=>0)private_cell(wmem caller_world)(fun a=>a=1))as R.
  { split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. }
  pose proof(Scope(fun a=>a=1)R 1 eq_refl)as Events.
  pose proof(Forall_inv Events)as Different; exact(Different eq_refl).
Qed.
