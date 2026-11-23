From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  MemoryFrame WriteCPS AssignmentCPS QuantifiedAssertions ReturnCall CallArguments SourceCall ProgramExec HybridContracts HybridInstantiation HybridProgram HybridEffects HybridHavoc
  LoopPrefixes HybridLoopEffects Havoc SourceLoop FramedLoopPrefixes EffectAnalysis
  SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples FramedLoopExamples.
Import ListNotations.
Definition two_local_state := State(Snapshot true[][private_cell;object_cell][][(3,Lit 1);(4,Lit 2)][])[].
Definition inferred_havoc := select_havoc no_solver two_local_state(effect_hints local_body).
Example only_the_assigned_local_is_selected : inferred_havoc private_cell=true /\ inferred_havoc object_cell=false.
Proof. split; reflexivity. Qed.
Example inferred_havoc_preserves_the_other_local :
  loop_seed(fun _=>true)inferred_havoc two_local_state 0=
  (State(Snapshot false[][Storage(Cell(Lit 1)0(Some(Sym 0)));object_cell][][(3,Lit 1);(4,Lit 2)][])[],1).
Proof. reflexivity. Qed.
Definition alias_state := State(Snapshot true[][private_cell;object_cell][][(3,Lit 1);(4,Lit 1)][])[].
Definition aliased_write := PAssign 1(LocalLvalue 4)(CAtom(EValue(Lit 0)))0.
Example two_names_one_address_is_not_ignored :
  select_havoc no_solver alias_state(effect_hints aliased_write)private_cell=true.
Proof. reflexivity. Qed.
Definition pointer_write := PAssign 1(DerefLvalue(CAtom(ELocal 3 0)))(CAtom(EValue(Lit 0)))0.
Example pointer_write_is_conservative :
  select_havoc no_solver two_local_state(effect_hints pointer_write)private_cell=true /\
  select_havoc no_solver two_local_state(effect_hints pointer_write)object_cell=true.
Proof. split; reflexivity. Qed.
Example missing_binding_is_conservative :
  select_havoc no_solver two_local_state[LocalWrite 99]object_cell=true.
Proof. reflexivity. Qed.
Definition both_branches := PIf(CAtom(EValue(Lit 1)))local_body(PAssign 1(LocalLvalue 4)(CAtom(EValue(Lit 0)))0).
Example both_branch_targets_are_covered :
  write_targets(effect_hints both_branches)(gamma(freeze two_local_state))=Some[Lit 1;Lit 2].
Proof. reflexivity. Qed.
Example calls_record_the_return_destination :
  effect_hints(PCall 1 40[CAtom(EValue(Lit 1))]4 0)=[CallSite 40[CAtom(EValue(Lit 1))];LocalWrite 4].
Proof. reflexivity. Qed.

Definition inferred_local_loop := exec_source_loop no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater hybrid_bit_specs 0 9(fun _=>true)(fun _=>false)
  (select_havoc no_solver hybrid_caller_state(effect_hints local_body))choose_atom
  hybrid_caller_state local_invariant local_guard local_body 0[](fun _=>pass_arm).
Example inferred_loop_actual_log : inferred_local_loop=(true,local_entry_log++computed_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque exec_source_loop.
Theorem actual_loop_with_inferred_havoc_is_safe :
  while_prefix_safe hybrid_bit_impl(fun _=>0)local_guard local_body caller_world /\
  forall count after,while_prefix hybrid_bit_impl(fun _=>0)local_guard local_body count caller_world after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning no_pred parameter_nl(fun _=>0)after local_invariant pc) /\
    exists events,hybrid_effect_prefix no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
      local_guard local_body count caller_world after events.
Proof.
  eapply(@source_loop_prefix_with_analysis no_pred parameter_nl hybrid_bit_impl(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater hybrid_bit_specs 0 9
    (fun _=>true)(fun _=>false)choose_atom hybrid_caller_state caller_world
    local_invariant local_guard local_body 0[](fun _=>pass_arm)(local_entry_log++computed_log)).
  - exact hybrid_bit_interfaces.
  - exact choose_atom_scoped.
  - exact hybrid_caller_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intro n; exact pass_arm_preserves.
  - intros r[Eq|F]; [subst r|contradiction]. eexists; split; [reflexivity|].
    apply no_calls_need_no_protection; apply writes_only_has_no_calls; reflexivity.
  - exact inferred_loop_actual_log.
  - apply Forall_app; split; [exact local_entry_log_valid|exact local_log_valid].
Qed.

(* This does not assume that two differently named local variables have
   distinct addresses. Separation must follow from actual address facts. *)
Theorem unselected_local_value_preservation pred nl specs rho check s w c events p :
  symcheck_sound check -> models pred nl rho s w ->
  Forall(describes_event pred nl specs rho(wenv w)(effect_hints local_body))events ->
  traced_frame events w p ->
  select_havoc check s(effect_hints local_body)(Storage c)=false ->
  wperm w(denote rho(address c)) ->
  wmem p(denote rho(address c))=wmem w(denote rho(address c)).
Proof.
  intros Sound Model Summary Frame Unselected Owned.
  destruct(@summarized_preservation pred nl specs rho(wenv w)(effect_hints local_body)events(denote rho(address c))Summary
    ltac:(apply no_calls_need_no_protection; apply writes_only_has_no_calls; reflexivity))as[Storage Values].
  pose proof(@unselected_storage_not_written pred nl rho check s w(effect_hints local_body)c Sound Model Unselected)as Away.
  symmetry; exact(proj2(traced_memory Frame Owned(Values Away))).
Qed.

Definition empty_precise_template := HybridTemplate None QEmp.
Definition empty_precise_specs : hybrid_specification_table := fun _=>HybridFunctionSpec
  empty_precise_template empty_precise_template choose_atom keep_nothing no_private.
Lemma precise_emp_call_protects_every_address rho env hints a :
  calls_protect no_pred parameter_nl empty_precise_specs rho env hints a.
Proof.
  intros fn es values before consumed Site Env Args Sub Pre.
  cbn in Pre|-*; exact(Pre a).
Qed.
Definition call_body := PCall 1 40[CAtom(EValue(Lit 1))]4 0.
Example precise_call_only_havocs_its_destination :
  select_havoc no_solver two_local_state(effect_hints call_body)private_cell=false /\
  select_havoc no_solver two_local_state(effect_hints call_body)object_cell=true.
Proof. split; reflexivity. Qed.
Theorem imprecise_emp_does_not_supply_a_frame :
  ~calls_protect no_pred parameter_nl hybrid_bit_specs(fun _=>0)(wenv hybrid_world)(effect_hints call_body)2.
Proof.
  intro Protected.
  apply(@Protected 40[CAtom(EValue(Lit 1))][1]hybrid_world(fun _=>False)).
  - left; reflexivity.
  - reflexivity.
  - constructor; [constructor; constructor|constructor].
  - intros a F; contradiction.
  - split.
    + split; [left; reflexivity|]. split; [discriminate|exists 7; reflexivity].
    + intros a F; contradiction.
Qed.

Definition two_world := World(wmem hybrid_world)(wperm hybrid_world)
  (fun x=>if Nat.eq_dec x 3 then Some 1 else if Nat.eq_dec x 4 then Some 2 else None).
Lemma two_local_model : models no_pred parameter_nl(fun _=>0)two_local_state two_world.
Proof.
  pose proof(hybrid_entry_model(fun _=>0))as[Heap Rest]. split; [exact Heap|].
  split; [constructor|]. split.
  - constructor; [reflexivity|]. constructor; [reflexivity|constructor].
  - split; constructor.
Qed.
Definition two_after := written_world two_world 1 0 0.
Lemma two_body_effect : hybrid_effect_run no_pred parameter_nl hybrid_bit_specs hybrid_bit_impl(fun _=>0)
  two_world local_body two_after[Wrote 1].
Proof.
  econstructor; [constructor; reflexivity|constructor; constructor|].
  econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Theorem untouched_local_still_contains_9 : wmem two_after 2=Some(0,Some 9).
Proof.
  assert(wmem two_after 2=wmem two_world 2)as Equal.
  { eapply(@unselected_local_value_preservation no_pred parameter_nl hybrid_bit_specs(fun _=>0)no_solver
      two_local_state two_world(Cell(Lit 2)0(Some(Lit 9)))[Wrote 1]two_after).
    - exact no_solver_sound.
    - exact two_local_model.
    - eapply actual_effects_match_syntax; exact two_body_effect.
    - exact(proj1(hybrid_effects_preserve two_body_effect)).
    - reflexivity.
    - right; reflexivity. }
  rewrite Equal; reflexivity.
Qed.
