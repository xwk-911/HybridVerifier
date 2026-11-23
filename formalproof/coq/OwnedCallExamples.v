From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume QuantifiedControl QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS WriteBounds CallBounds ReturnCall
  AssignmentCPS CallArguments SourceCall ProgramExec HybridContracts HybridInstantiation HybridCallBoundary HybridProgram
  HybridEffects HybridHavoc LoopPrefixes HybridLoopEffects Havoc LocalFrame SourceLoop FramedLoopPrefixes EffectAnalysis OwnedCallAnalysis
  SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples
  LoopBackedgeExamples SourceLoopExamples FramedLoopExamples EffectAnalysisExamples.
Import ListNotations.
Definition protected_specs : hybrid_specification_table := fun _=>HybridFunctionSpec
  parameter_pre parameter_post choose_atom keep_nothing outside_arguments.
Lemma protected_interfaces : hybrid_interfaces no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater protected_specs hybrid_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - intro fn; exact bit_hybrid_contract.
  - intro fn; exact choose_atom_scoped.
  - intros fn s args rho w n Model Bs Ba rho' Agree r p Kept; discriminate.
Qed.
Lemma literal_one_arguments rho w values :
  arguments_evaluate rho w[CAtom(EValue(Lit 1))]values -> values=[1].
Proof.
  intro Args; eapply arguments_evaluate_deterministic; [exact Args|constructor; [constructor; constructor|constructor]].
Qed.
Theorem owned_old_is_protected rho env :
  owned_calls_protect no_pred parameter_nl protected_specs rho env(effect_hints one_iteration)2.
Proof.
  intros fn es values before consumed[Site|[Impossible|F]]Env Args Sub Pre Own; try discriminate; try contradiction.
  inversion Site; subst fn es; apply literal_one_arguments in Args; subst values.
  split; [exact Own|]. intros[Eq|F]; discriminate||contradiction.
Qed.
Theorem unconditional_protection_was_too_strong :
  ~calls_protect no_pred parameter_nl protected_specs(fun _=>0)(wenv caller_world)(effect_hints one_iteration)2.
Proof.
  intro Protect.
  assert(event_preserves(call_event parameter_pre(fun _=>False)(outside_arguments[1]caller_world))2)as P.
  { apply(@Protect 40[CAtom(EValue(Lit 1))][1]caller_world(fun _=>False)).
    - left; reflexivity.
    - reflexivity.
    - constructor; [constructor; constructor|constructor].
    - intros a F; contradiction.
    - split; [split; [reflexivity|split; [discriminate|exists 7; reflexivity]]|intros a F; contradiction]. }
  destruct P as[Own Away]; discriminate.
Qed.
Definition keep_old r := match r with Storage(Cell(Lit 2)_ _)=>true|_=>false end.
Definition private_loop := exec_source_loop no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  protected_specs 0 9 keep_old keep_old(select_havoc no_solver two_local_state(effect_hints one_iteration))current_cell_plan
  two_local_state storage_invariant loop_guard one_iteration 0[](fun _=>pass_arm).
Definition private_loop_log := Eval cbv in (snd private_loop).
Example private_loop_succeeds : private_loop=(true,private_loop_log).
Proof. vm_compute; reflexivity. Qed.
Example private_loop_vc_count : length private_loop_log=16.
Proof. reflexivity. Qed.
Lemma stored_cell rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) -> cell_goal no_pred(Cell(Lit 1)0(Some v))rho w.
Proof. intros Model Member; exact(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member)). Qed.
Lemma stored_formula rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  assertion_goal no_pred(QExists(QAtom(QData(QFree(Lit 1))0(Some(QBound 0)))))rho w.
Proof. intros Model Member; destruct(stored_cell rho s w v Model Member)as[p[Sub Cell]]; exists p; split; [exact Sub|exists(denote rho v); exact Cell]. Qed.
Lemma stored_invariant rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) -> hybrid_goal no_pred parameter_nl storage_invariant rho w.
Proof.
  intros Model Member; destruct(stored_cell rho s w v Model Member)as[p[Sub Cell]].
  exists p; split; [exact Sub|]. split; [eapply stored_read; [exact Model|exact Member]|exists(denote rho v); exact Cell].
Qed.
Lemma stored_nl_emp rho s w v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell(Lit 1)0(Some v)))(h s) -> hybrid_goal no_pred parameter_nl local_invariant rho w.
Proof.
  intros Model Member; exists(fun _=>False); split; [intros a F; contradiction|]. split.
  - eapply stored_read; [exact Model|exact Member].
  - intros a F; contradiction.
Qed.
Ltac basic_vc := intros rho w Model;
  lazymatch type of Model with
  | snapshot_models _ _ _ ?snap _ =>
    let hs := eval cbn in(h snap) in
    lazymatch hs with
    | Storage(Cell _ _ (Some ?value))::_ => first
      [solve[eapply(@stored_cell rho snap w value); [exact Model|left; reflexivity]]
      |solve[eapply(@stored_formula rho snap w value); [exact Model|left; reflexivity]]
      |solve[eapply(@stored_invariant rho snap w value); [exact Model|left; reflexivity]]
      |solve[eapply(@stored_nl_emp rho snap w value); [exact Model|left; reflexivity]]
      |solve[eapply(@stored_read rho snap w value); [exact Model|left; reflexivity]]
      |solve[eapply(@stored_write rho snap w value); [exact Model|left; reflexivity]]
      |solve[exists(fun _=>False); split; intros a F; contradiction]]
    end
  end.
Lemma private_loop_log_valid : log_valid no_pred parameter_nl private_loop_log.
Proof.
  do 15 (constructor; [basic_vc|]). constructor; [|constructor].
  intros rho w Model pc po Sub[NL[value[N[Value Foot]]]]Heap a C O.
  apply Foot in C.
  destruct Heap as[p[rest[D[Join[[N2[Value2 Foot2]]Emp]]]]].
  apply Join in O; destruct O as[O|O]; [apply Foot2 in O; congruence|exact(Emp a O)].
Qed.
Local Opaque exec_source_loop.
Theorem private_hybrid_loop_prefixes :
  while_prefix_safe hybrid_bit_impl(fun _=>0)loop_guard one_iteration two_world /\
  forall count after,while_prefix hybrid_bit_impl(fun _=>0)loop_guard one_iteration count two_world after ->
    (exists pc,subperm pc(wperm after) /\ hybrid_meaning no_pred parameter_nl(fun _=>0)after storage_invariant pc) /\
    exists events,hybrid_effect_prefix no_pred parameter_nl protected_specs hybrid_bit_impl(fun _=>0)
      loop_guard one_iteration count two_world after events.
Proof.
  eapply(@source_loop_prefix_with_owned_analysis no_pred parameter_nl hybrid_bit_impl(fun _=>0)
    (fun _ _=>false)no_solver empty_write_updater empty_call_updater protected_specs 0 9 keep_old keep_old current_cell_plan
    two_local_state two_world storage_invariant loop_guard one_iteration 0[](fun _=>pass_arm)private_loop_log).
  - exact protected_interfaces.
  - exact current_cell_plan_scoped.
  - exact two_local_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intro next; exact pass_arm_preserves.
  - intros r[Eq|F]; [subst r|contradiction]. eexists; split; [reflexivity|apply owned_old_is_protected].
  - exact private_loop_succeeds.
  - exact private_loop_log_valid.
Qed.

Theorem old_survives_every_private_iteration count after :
  while_prefix hybrid_bit_impl(fun _=>0)loop_guard one_iteration count two_world after ->
  wperm after 2 /\ wmem after 2=Some(0,Some 9).
Proof.
  intro Prefix; destruct(proj2 private_hybrid_loop_prefixes count after Prefix)as[Inv[events Effects]].
  destruct(@owned_call_prefix_preserves no_pred parameter_nl protected_specs hybrid_bit_impl(fun _=>0)
    loop_guard one_iteration count two_world after events 2 Effects(owned_old_is_protected _ _)
    ltac:(right; reflexivity))as[Protected Own].
  assert(~may_write(effect_hints one_iteration)(wenv two_world)2)as Away.
  { exact(@unselected_storage_not_written no_pred parameter_nl(fun _=>0)no_solver two_local_state two_world
      (effect_hints one_iteration)(Cell(Lit 2)0(Some(Lit 9)))no_solver_sound two_local_model eq_refl). }
  pose proof(@storage_and_write_bounds_preserve no_pred parameter_nl protected_specs(fun _=>0)(wenv two_world)
    (effect_hints one_iteration)events 2(prefix_effects_match_syntax Effects)Protected Away)as Preserved.
  pose proof(traced_memory(proj1(hybrid_prefix_preserves Effects))ltac:(right; reflexivity)Preserved)as[Owned Equal].
  split; [exact Own|rewrite <-Equal; reflexivity].
Qed.

Fixpoint repeated_private_calls count := match count with
  | 0=>two_world
  | S k=>written_world(written_world(repeated_private_calls k)1 0 2)1 0 1 end.
Lemma repeated_flag_shape count :
  wenv(repeated_private_calls count)3=Some 1 /\ wperm(repeated_private_calls count)1 /\
  wmem(repeated_private_calls count)1=Some(0,Some(if Nat.eqb count 0 then 7 else 1)).
Proof.
  induction count; [split; [reflexivity|split; [left; reflexivity|reflexivity]]|].
  destruct IHcount as[Env[Own Mem]]; split; [exact Env|]. split; [exact Own|reflexivity].
Qed.
Lemma private_call_step count : program_runs hybrid_bit_impl(fun _=>0)(repeated_private_calls count)
  one_iteration(repeated_private_calls(S count)).
Proof.
  destruct(repeated_flag_shape count)as[Env[Own Mem]].
  eapply PR_call with(values:=[1])(address:=1)(result:=1)(middle:=written_world(repeated_private_calls count)1 0 2).
  - constructor; [constructor; constructor|constructor].
  - exact Env.
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
    econstructor; [exact Own|discriminate|exact Mem].
  - econstructor; [exact Own|discriminate|reflexivity].
Qed.
Lemma append_private_iteration impl rho guard body count initial before after value :
  while_prefix impl rho guard body count initial before -> cevaluates rho before guard value -> value<>0 ->
  program_runs impl rho before body after -> while_prefix impl rho guard body(S count)initial after.
Proof. intro Prefix; induction Prefix; intros Guard NZ Run; [econstructor; eauto; constructor|econstructor; eauto]. Qed.
Theorem arbitrarily_many_private_calls count :
  while_prefix hybrid_bit_impl(fun _=>0)loop_guard one_iteration count two_world(repeated_private_calls count).
Proof.
  induction count; [constructor|]. destruct(repeated_flag_shape count)as[Env[Own Mem]].
  eapply append_private_iteration with(value:=if Nat.eqb count 0 then 7 else 1).
  - exact IHcount.
  - constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
  - destruct(Nat.eqb count 0); discriminate.
  - exact(private_call_step count).
Qed.
Corollary old_is_9_after_any_number_of_calls count :
  wmem(repeated_private_calls count)2=Some(0,Some 9).
Proof. exact(proj2(old_survives_every_private_iteration count _ (arbitrarily_many_private_calls count))). Qed.

Definition exposed_call := PCall 10 40[CAtom(EValue(Lit 2))]3 0.
Theorem exposing_old_address_invalidates_its_protection :
  ~owned_calls_protect no_pred parameter_nl protected_specs(fun _=>0)(wenv two_world)(effect_hints exposed_call)2.
Proof.
  intro Protect.
  assert(event_preserves(call_event parameter_pre(fun _=>False)(outside_arguments[2]two_world))2)as P.
  { apply(@Protect 40[CAtom(EValue(Lit 2))][2]two_world(fun _=>False)).
    - left; reflexivity.
    - reflexivity.
    - constructor; [constructor; constructor|constructor].
    - intros a F; contradiction.
    - split; [split; [right; reflexivity|split; [discriminate|exists 9; reflexivity]]|intros a F; contradiction].
    - right; reflexivity. }
  destruct P as[Own Away]; apply Away; left; reflexivity.
Qed.
