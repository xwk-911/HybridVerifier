From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl QuantifiedSupport
  ResourceProduction ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS ConsumeBounds SourceCall ProgramExec
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopControl Havoc HavocExit LoopAfter SourceLoop
  DeclarationCPS FiniteExecution LoopPrefixes LoopBodyInterface RecursiveLoopPrefixes
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples MixedAssertions MixedMatching MixedProgram MixedProgramExamples MixedLoopRules MixedLoopPrefixes.
Import ListNotations.

Definition nested_storage_invariant := HSep (HNL 0 [QFree(Lit 1)] QEmp)
  (HPhi(QExists(QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))).
Definition nested_cell_plan : plan_selector := fun s args n=>PlanSep PlanAtom(current_cell_plan s args n).
Lemma nested_cell_plan_scoped : selector_scoped nested_cell_plan.
Proof. intros s args n Bs Ba; exact(current_cell_plan_scoped s args n Bs Ba). Qed.
Definition nested_runner := mixed_program_body no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater mixed_bit_specs 0 one_iteration.
Definition nested_after next out log := exec_mixed_program no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater mixed_bit_specs 0 out tail_program next log(fun _=>pass_arm).
Definition nested_loop_attempt := mixed_exec_loop_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)(fun _=>false)(fun _=>false)nested_cell_plan 9 nested_runner
  hybrid_caller_state nested_storage_invariant loop_guard 0[]nested_after.
Definition nested_loop_log := Eval cbv in snd nested_loop_attempt.
Example nested_loop_generates_the_complete_log : nested_loop_attempt=(true,nested_loop_log) /\length nested_loop_log=15.
Proof. split; reflexivity. Qed.
Example double_produce_has_one_ownership_copy :
  mixed_well_formed_guarded no_solver loop_base nested_storage_invariant loop_guard 0[] (fun _=>pass_arm)=(true,[]) /\
  mixed_well_formed_guarded no_solver loop_base nested_storage_invariant loop_guard 0[] (fun n s l=>(Nat.eqb n 4 && Nat.eqb(length(h(freeze s)))1,l))=(true,[]).
Proof. split; reflexivity. Qed.

Lemma first_mixed_invariant loc s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC loc s(mixed_goal no_pred parameter_nl nested_storage_invariant)).
Proof.
  intros Member rho w Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub Stored]].
  exists p; split; [exact Sub|]. exists(fun _=>False),p; split; [intros a F; contradiction|].
  split; [intro a; tauto|]. split.
  - split; [exact(@first_cell_read rho s w(Lit 1)0 v Model Member)|intros a F; contradiction].
  - exists(denote rho v); exact Stored.
Qed.
Definition nested_invariant_choice v := MCSequence (MCNL (NLAtom 0 [Lit 1]) (FSpine CEmp))
  (MCFormal (FSpine (CResource (Storage (Cell (Lit 1) 0 (Some v)))))).
Lemma first_mixed_invariant_choice loc s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC loc s(mixed_plan_goal no_pred parameter_nl(nested_invariant_choice v))).
Proof.
  intros Member rho w Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub Stored]].
  exists p; split; [exact Sub|]. exists(fun _=>False),p; split; [intros a F; contradiction|].
  split; [intro a; tauto|]. split; [|exact Stored].
  split; [exact(@first_cell_read rho s w(Lit 1)0 v Model Member)|intros a F; contradiction].
Qed.
Lemma first_mixed_call loc s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC loc s(mixed_goal no_pred parameter_nl nested_pre_instance)).
Proof.
  intros Member rho w Model; exists(fun _=>False); split; [intros a F; contradiction|].
  exists(fun _=>False),(fun _=>False); split; [intros a F; contradiction|].
  split; [intro a; tauto|]. split; [|intros a F; contradiction].
  split; [exact(@first_cell_read rho s w(Lit 1)0 v Model Member)|intros a F; contradiction].
Qed.
Ltac mixed_current_vc := lazymatch goal with
  |- vc_valid _ _ (HVC ?loc ?s _) =>let hs:=eval cbv in(h s)in
    lazymatch hs with Storage(Cell(Lit 1)0(Some ?v))::_ =>
      first[exact(first_storage s v(or_introl eq_refl))
        |exact(first_mixed_invariant loc s v(or_introl eq_refl))
        |exact(first_mixed_invariant_choice loc s v(or_introl eq_refl))
        |exact(first_mixed_call loc s v(or_introl eq_refl))]end end.
Lemma nested_loop_log_valid : log_valid no_pred parameter_nl nested_loop_log.
Proof.
  do 15(constructor; [first[solve[ordinary_vc]|solve[mixed_current_vc]
    |solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Local Opaque mixed_exec_loop_with exec_mixed_program.

Lemma nested_prefix_environment count after :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count after ->
  wenv after 3=Some 1.
Proof.
  intro Prefix; induction Prefix; [reflexivity|].
  rewrite(@body_preserves_environment hybrid_bit_impl(fun _=>0)before one_iteration after bit_calls_preserve_environment H1); exact IHPrefix.
Qed.
Lemma nested_seed_realizes count reached :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count reached ->
  seed_realizes no_pred parameter_nl(fun _=>0)0
    (fst(loop_seed(fun _=>false)(fun _=>false)hybrid_caller_state 0))
    (snd(loop_seed(fun _=>false)(fun _=>false)hybrid_caller_state 0))reached.
Proof.
  intro Prefix; exists(fun _=>0); split; [intros z H; lia|]. split; [lia|]. split.
  - apply base_model; exact(nested_prefix_environment count reached Prefix).
  - split; [split; [constructor|reflexivity]|intros z H; contradiction].
Qed.
Theorem all_mixed_loop_prefixes_are_safe count reached :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count reached ->
  mixed_cutpoint no_pred parameter_nl(fun _=>0)nested_storage_invariant loop_guard reached /\
  forall value,cevaluates(fun _=>0)reached loop_guard value ->value<>0 ->program_safe hybrid_bit_impl(fun _=>0)reached one_iteration.
Proof.
  apply(@mixed_source_prefixes_with no_pred parameter_nl(fun _=>0)(fun _ _=>false)no_solver 9
    (fun _=>false)(fun _=>false)(fun _=>false)nested_cell_plan nested_runner(mixed_program_vars mixed_bit_specs one_iteration)
    (fun rho w=>program_safe hybrid_bit_impl rho w one_iteration)(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)
    hybrid_caller_state caller_world nested_storage_invariant loop_guard 0[]nested_after nested_loop_log).
  - exact no_solver_sound.
  - intros p args Accepted; discriminate.
  - exact nested_cell_plan_scoped.
  - apply mixed_program_body_keeps_log.
  - apply mixed_program_body_sound; exact mixed_bit_interfaces.
  - apply mixed_program_body_agrees.
  - intros before after Fin Run; eapply program_preserves_finiteness; [exact bit_calls_are_finite|exact Run|exact Fin].
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - exact caller_finite.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros next out ll v H; apply exec_mixed_program_keeps_log; [intros n st l vc Member; exact Member|exact H].
  - exact nested_seed_realizes.
  - exact(proj1 nested_loop_generates_the_complete_log).
  - exact nested_loop_log_valid.
Qed.

Local Transparent mixed_exec_loop_with exec_mixed_program.
Definition nested_body_log := Eval cbv in snd(mixed_check_framed_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)nested_cell_plan nested_runner loop_base nested_storage_invariant loop_guard 0[]).
Definition nested_entry_log := Eval cbv in snd(mixed_consume_loop_entry no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)nested_cell_plan hybrid_caller_state nested_storage_invariant loop_guard 0[](fun _=>pass_arm)).
Example actual_nested_exit_reconstruction :
  mixed_produce_exit_guarded no_solver exit_base nested_storage_invariant loop_guard 1(nested_entry_log++nested_body_log)nested_after=(true,nested_loop_log).
Proof. reflexivity. Qed.
Local Opaque mixed_exec_loop_with exec_mixed_program.
Theorem every_mixed_exit_reaches_tail count after :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count after ->
  cevaluates(fun _=>0)after loop_guard 0 ->program_post no_pred parameter_nl(fun _=>0)1 after nested_after.
Proof.
  intros Prefix Guard.
  destruct(proj1(all_mixed_loop_prefixes_are_safe count after Prefix))as[Fin[Eval[pc[Sub Inv]]]].
  eapply(@mixed_produce_exit_guarded_sound no_pred parameter_nl(fun _=>0)no_solver exit_base after nested_storage_invariant loop_guard
    1(fun _=>False)pc(nested_entry_log++nested_body_log)nested_after nested_loop_log).
  - exact no_solver_sound.
  - apply exit_base_model; exact(nested_prefix_environment count after Prefix).
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros a F; contradiction.
  - intros a F; contradiction.
  - exact Inv.
  - exact Sub.
  - intros a H F; contradiction.
  - exact Guard.
  - intros next out ll v H; apply exec_mixed_program_keeps_log; [intros n st l vc Member; exact Member|exact H].
  - exact actual_nested_exit_reconstruction.
  - exact nested_loop_log_valid.
Qed.
Theorem every_mixed_exit_has_safe_tail count after :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count after ->
  cevaluates(fun _=>0)after loop_guard 0 ->
  program_result no_pred parameter_nl hybrid_bit_impl(fun _=>0)after 1 tail_program(fun _=>pass_arm).
Proof.
  intros Prefix Guard.
  destruct(every_mixed_exit_reaches_tail count after Prefix Guard)as[rho1[next[out[ll[lf[A[Le[M[W[B[Run[Vl Vf]]]]]]]]]]]].
  apply(@mixed_result_rebase mixed_bit_specs no_pred parameter_nl hybrid_bit_impl(fun _=>0)rho1 after 1 next tail_program
    (fun _=>pass_arm)A Le ltac:(intros x H; contradiction)).
  eapply(@exec_mixed_program_sound tail_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater mixed_bit_specs 0 out after rho1 next ll(fun _=>pass_arm)lf).
  - exact mixed_bit_interfaces.
  - exact M.
  - exact W.
  - exact B.
  - intros x H; contradiction.
  - intros n st l vc Member; exact Member.
  - exact Run.
  - exact Vf.
Qed.
Theorem mixed_loop_has_arbitrary_finite_prefixes count :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world count(repeat_one count).
Proof.
  induction count; [constructor|].
  destruct(repeat_one_shape count)as[Env[Own Mem]].
  eapply BP_step with(value:=if Nat.eqb count 0 then 7 else 1); [exact IHcount| | |exact(repeat_one_step count)].
  - constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
  - destruct(Nat.eqb count 0); discriminate.
Qed.
Lemma mixed_loop_can_exit :
  body_prefix(fun rho w after=>program_runs hybrid_bit_impl rho w one_iteration after)(fun _=>0)loop_guard caller_world 1 hybrid_bit_zero_world /\
  cevaluates(fun _=>0)hybrid_bit_zero_world loop_guard 0.
Proof.
  split.
  - eapply BP_step with(value:=7); [constructor|exact initial_guard|discriminate|exact iteration_zero].
  - constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
Qed.

(* A failed body cannot be accepted just because the exit attempt passes.
   The added check is interpreted in the actual entry, before any havoc. *)
Local Transparent mixed_exec_loop_with.
Definition mixed_failed_body_attempt guard := mixed_exec_loop_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)(fun _=>false)(fun _=>false)choose_atom 19(fun _ _ ll _=>(false,ll))
  hybrid_caller_state(HPhi QEmp)guard 0[](fun _=>pass_arm).
Definition mixed_recovery_check := HVC 19(freeze hybrid_caller_state)(loop_exit_goal(CAtom(EValue(Lit 1)))).
Example mixed_failed_body_preserves_recovery_check :
  fst(mixed_failed_body_attempt(CAtom(EValue(Lit 1)) ))=true /\
  In mixed_recovery_check(snd(mixed_failed_body_attempt(CAtom(EValue(Lit 1))))).
Proof. split; [reflexivity|left; reflexivity]. Qed.
Theorem mixed_failed_reachable_body_is_rejected :
  ~log_valid no_pred parameter_nl(snd(mixed_failed_body_attempt(CAtom(EValue(Lit 1))))).
Proof.
  intro Valid; apply Forall_forall with(x:=mixed_recovery_check)in Valid;
    [|exact(proj2 mixed_failed_body_preserves_recovery_check)].
  pose proof(Valid(fun _=>0)caller_world hybrid_caller_model)as Zero.
  assert(cevaluates(fun _=>0)caller_world(CAtom(EValue(Lit 1)))1)as One by(constructor; constructor).
  pose proof(@cevaluates_deterministic(fun _=>0)caller_world(CAtom(EValue(Lit 1)))1 One 0 Zero); discriminate.
Qed.
