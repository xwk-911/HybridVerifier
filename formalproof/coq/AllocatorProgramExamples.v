From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions ConditionalEval BranchCPS PredicateConsume StorageConsume PredicatePrecision
  QuantifiedAssertions QuantifiedSupport ProductionBounds MemoryFrame WriteCPS WriteBounds AssignmentCPS ReturnCall FreshCall CallBounds TemplateCall
  SourceCall ProgramExec DeclarationCPS FiniteExecution SourceExamples HybridCallBoundary HybridSourceCall MixedAssertions MixedContractKinds
  MixedProgram ObjectAllocation MixedAllocationCall FiniteMixedCalls AllocatorTemplate AllocatorSourceCall AllocatingProgram.
Import ListNotations.
Set Implicit Arguments.

Definition node_post := HPhi(QSep(QAtom(QData(QBound 0)0 None))
  (QAtom(QData(QBinary Nat.add(QBound 0)(QFree(Lit 1)))1 None))).
Definition node_implementation : function_semantics := fun _ _ before result after=>concrete_allocate before[0;1]result after.
Definition node_spec := MixedFunctionSpec(HPhi QEmp)node_post(fun _ _ _=>PlanAtom)(fun _ _ _=>false)(fun _ _ _=>False).
Definition node_specs : mixed_specification_table := fun _=>node_spec.
Definition node_allocations : nat->option(list nat) := fun _=>Some[0;1].
Lemma node_post_after_allocate rho args before base : base<>0 ->
  mixed_meaning no_pred read_nl rho(base::args)(object_world before base[0;1])node_post(slot_region base 2).
Proof.
  intro N; cbn.
  exists(fun a=>a=base),(fun a=>a=base+1); split; [intros a A B; lia|]. split.
  - unfold joins,slot_region; intro a; lia.
  - split.
    + split; [exact N|]. split; [exists None; change(object_memory(wmem before)base[0;1]base=Some(0,None)); replace base with(base+0)at 2 by lia; apply object_memory_slot; reflexivity|intro a; reflexivity].
    + split; [lia|]. split; [exists None; change(object_memory(wmem before)base[0;1](base+1)=Some(1,None)); apply object_memory_slot; reflexivity|intro a; reflexivity].
Qed.
Theorem concrete_allocator_has_finite_contract fn :
  finite_mixed_contract no_pred read_nl node_implementation fn(fun _ _ _=>False)(HPhi QEmp)node_post(Some[0;1]).
Proof.
  intros rho values before pc kind Fin Sub Pre; destruct Pre as[Kind Empty]; subst kind; split.
  - apply allocation_progress; [exact Fin|discriminate].
  - intros base after Actual; inversion Actual as[w types r Nonempty Fresh]; subst.
    exists(slot_region base 2); split.
    + apply allocated_call_effect; [exact Fresh|intros a F; contradiction].
    + split; [apply node_post_after_allocate; exact(proj1 Fresh)|]. split.
      * intros a Own; right; exact Own.
      * split; [|apply concrete_allocate_allocator_effect; exact Actual].
        apply(@allocated_return_disjoint false before pc(fun _=>False)[0;1]base(slot_region base 2));
          [exact Fresh|intros a F; contradiction|intros a H; exact H].
Qed.
Lemma node_calls_preserve_finiteness : functions_preserve_finiteness node_implementation.
Proof. intros fn args before result after Fin Actual; inversion Actual; subst; apply allocation_finite,Fin. Qed.
Lemma node_interfaces : allocating_interfaces no_pred read_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  node_specs node_allocations node_implementation.
Proof.
  constructor.
  - exact no_solver_sound.
  - apply conservative_policy_sound.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - apply concrete_allocator_has_finite_contract.
  - intros fn s args n Bs Ba x H; contradiction.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
  - exact node_calls_preserve_finiteness.
Qed.

Definition allocator_caller := State(Snapshot true[][Storage(Cell(Lit 1)0(Some(Lit 7)))][Storage(Cell(Lit 1)0(Some(Lit 7)))][(3,Lit 1)][]) [].
Definition allocate_twice := PSeq(PCall 60 0[]3 0)(PSeq(PCall 61 0[]3 0)(PAssign 62(LocalLvalue 3)(CAtom(EValue(Lit 9)))0)).
Definition allocate_twice_attempt := exec_allocating_program no_pred read_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  node_specs node_allocations 0 allocator_caller allocate_twice 0[](fun _=>pass_arm).
Definition allocate_twice_log := Eval cbv in snd allocate_twice_attempt.
Example allocate_twice_computes : allocate_twice_attempt=(true,allocate_twice_log) /\length allocate_twice_log=10.
Proof. split; reflexivity. Qed.
Local Opaque exec_allocating_program.
Lemma allocator_caller_model rho : models no_pred read_nl rho allocator_caller w_entry.
Proof.
  assert(holds_in(data_at 1 0 7)w_entry)as Cell.
  { exists(fun a=>a=1); split; [intros a H; exact H|]. split; [lia|]. split; [reflexivity|intro a; reflexivity]. }
  split.
  - destruct Cell as[p[Sub C]]; exists p; split; [exact Sub|]. exists p,(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; tauto|]. split; [exact C|intros a F; contradiction].
  - split; [constructor; [exact Cell|constructor]|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Lemma snapshot_local_permission rho snap w : snapshot_models no_pred read_nl rho snap w ->
  (exists v,In(Storage(Cell(Lit 1)0(Some v)))(h snap)) ->cell_goal no_pred(Cell(Lit 1)0 None)rho w.
Proof.
  intros M[v Member]; destruct(@snapshot_resource_holds no_pred read_nl rho snap w(Storage(Cell(Lit 1)0(Some v)))M(or_introl Member))as[p[Sub C]].
  exists p; split; [exact Sub|]. eapply initialized_implies_permission; exact C.
Qed.
Lemma allocate_twice_checks_valid : log_valid no_pred read_nl allocate_twice_log.
Proof.
  repeat constructor; intros rho w Model;
    first [solve[exists(fun _=>False); split; intros a F; contradiction]|
      eapply snapshot_local_permission; [exact Model|eexists; cbn; repeat(first[left; reflexivity|right])]].
Qed.
Lemma caller_finite : finite_world w_entry.
Proof. exists 2; intros a Big; cbn; unfold m_entry; destruct(Nat.eq_dec a 1); [lia|]. split; [reflexivity|lia]. Qed.
Theorem allocated_program_sound : program_result no_pred read_nl node_implementation(fun _=>0)w_entry 0 allocate_twice(fun _=>pass_arm).
Proof.
  eapply(@exec_allocating_program_sound allocate_twice no_pred read_nl node_implementation(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater node_specs node_allocations 0 allocator_caller w_entry(fun _=>0)0[](fun _=>pass_arm)allocate_twice_log).
  - exact node_interfaces.
  - exact caller_finite.
  - apply allocator_caller_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact(proj1 allocate_twice_computes).
  - exact allocate_twice_checks_valid.
Qed.
Theorem two_actual_allocations_remain_finite rho before after : finite_world before ->
  program_runs node_implementation rho before allocate_twice after ->finite_world after.
Proof. intros Fin Run; eapply program_preserves_finiteness; [exact node_calls_preserve_finiteness|exact Run|exact Fin]. Qed.
