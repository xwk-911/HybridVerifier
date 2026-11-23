From Coq Require Import List Bool Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS WriteBounds AssignmentCPS
  TemplateCall SourceCall ProgramExec HybridContracts HybridProgram DeclarationCPS ScopeExitCPS LexicalStack FiniteExecution
  ScopedProgram ScopedSoundness ReturnCall SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples StackExamples.
Import ListNotations.
Lemma bit_calls_are_finite : functions_preserve_finiteness hybrid_bit_impl.
Proof.
  intros fn args before result after Fin[Fn[a[rest[Args[Bit Write]]]]]; eapply write_preserves_finiteness; eauto.
Qed.
Lemma checked_interfaces : lexical_interfaces no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  empty_declaration_updater empty_leave_updater hybrid_bit_specs hybrid_bit_impl.
Proof.
  constructor; [exact hybrid_bit_interfaces|exact bit_calls_are_finite|apply empty_declaration_updater_sound|
    exact empty_declaration_updater_scoped|apply empty_leave_updater_sound|exact empty_leave_updater_scoped].
Qed.
Definition nested_locals := LLocal 31 3 0(LLocal 32 3 0(LProgram PSkip)).
Definition local_branches := LConditional(CAtom(ELocal 3 0))nested_locals(LLocal 33 3 0(LProgram PSkip)).
Definition recursive_program := LSequence(LProgram hybrid_bit_program)local_branches.
Definition recursive_attempt := exec_lexical no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 hybrid_caller_state recursive_program 0[](fun _=>pass_arm).
Definition recursive_log := Eval cbv in snd recursive_attempt.
Example actual_recursive_execution : recursive_attempt=(true,recursive_log) /\length recursive_log=12.
Proof. split; reflexivity. Qed.
Lemma first_cell_read rho s w a T v : snapshot_models no_pred parameter_nl rho s w ->
  In(Storage(Cell a T(Some v)))(h s) ->read_access a T rho w.
Proof.
  intros Model Member.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell a T(Some v)))Model(or_introl Member))as R.
  destruct(@storage_holds_cell no_pred rho w(Cell a T(Some v))R)as[Own[N Value]].
  split; [exact Own|]. split; [exact N|exists(denote rho v); exact Value].
Qed.
Ltac known_read Model :=
  lazymatch type of Model with snapshot_models no_pred parameter_nl ?rho ?s ?w =>
    let hs:=eval cbv in(h s)in
    lazymatch hs with Storage(Cell ?a ?T(Some ?v))::_ =>
      exact(@first_cell_read rho s w a T v Model(or_introl eq_refl)) end end.
Ltac ordinary_vc := intros rho w Model;
  first[solve[known_read Model]
  |solve[lazymatch type of Model with snapshot_models no_pred parameter_nl ?rho ?s ?w =>
      let hs:=eval cbv in(h s)in lazymatch hs with Storage(Cell ?a ?T(Some ?v))::_ =>
        exact(@storage_vc_from_chunk s a T v(or_introl eq_refl)rho w Model) end end]
  |solve[exists(fun _=>False); split; intros a F; contradiction]
  |solve[exists(fun _=>False); split; [intros a F; contradiction|]; split; [known_read Model|intros a F; contradiction]]].
Lemma recursive_log_valid : log_valid no_pred parameter_nl recursive_log.
Proof. do 12(constructor; [ordinary_vc|]); constructor. Qed.
Lemma caller_finite : finite_world caller_world.
Proof.
  exists 2; intros a Bound; split.
  - cbn; unfold m_entry; destruct(Nat.eq_dec a 1); [exfalso; lia|reflexivity].
  - change(a<>1); lia.
Qed.
Local Opaque exec_lexical.
Theorem recursive_execution_is_sound : lexical_result no_pred parameter_nl hybrid_bit_impl(fun _=>0)caller_world 0 recursive_program(fun _=>pass_arm).
Proof.
  eapply(@exec_lexical_sound recursive_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0
    hybrid_caller_state caller_world(fun _=>0)0[](fun _=>pass_arm)recursive_log).
  - exact checked_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intro next; exact pass_arm_preserves.
  - exact(proj1 actual_recursive_execution).
  - exact recursive_log_valid.
Qed.
Definition first_local w := allocated_world w 3 0 2.
Definition second_local w := allocated_world(first_local w)3 0 3.
Definition restored_locals w := released_world(released_world(second_local w)3(wenv(first_local w)))2(wenv w).
Lemma nested_locals_run w : stack_fresh w 2 ->stack_fresh(first_local w)3 ->
  lexical_runs hybrid_bit_impl(fun _=>0)w nested_locals(restored_locals w).
Proof.
  intros Fresh2 Fresh3; eapply LR_local with(address:=2)(entered:=first_local w)
    (middle:=released_world(second_local w)3(wenv(first_local w))).
  - constructor; exact Fresh2.
  - eapply LR_local with(address:=3)(entered:=second_local w)(middle:=second_local w).
    + constructor; exact Fresh3.
    + constructor; constructor.
    + econstructor; [right; reflexivity|discriminate|reflexivity].
  - econstructor.
    + split; [left; right; reflexivity|discriminate].
    + discriminate.
    + reflexivity.
Qed.
Theorem zero_call_has_a_full_scoped_execution : lexical_runs hybrid_bit_impl(fun _=>0)caller_world recursive_program
  (restored_locals hybrid_bit_zero_final).
Proof.
  econstructor; [constructor; exact hybrid_bit_zero_trace|].
  eapply LR_true with(v:=22).
  - constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
  - discriminate.
  - apply nested_locals_run.
    + split; [discriminate|]. split; [reflexivity|intro Eq; discriminate].
    + split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
Qed.
Theorem one_call_has_a_full_scoped_execution : lexical_runs hybrid_bit_impl(fun _=>0)caller_world recursive_program
  (restored_locals hybrid_bit_one_final).
Proof.
  econstructor; [constructor; exact hybrid_bit_one_trace|].
  eapply LR_true with(v:=11).
  - constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
  - discriminate.
  - apply nested_locals_run.
    + split; [discriminate|]. split; [reflexivity|intro Eq; discriminate].
    + split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
Qed.
Theorem both_scoped_outcomes_are_modeled :
  program_post no_pred parameter_nl(fun _=>0)0(restored_locals hybrid_bit_zero_final)(fun _=>pass_arm) /\
  program_post no_pred parameter_nl(fun _=>0)0(restored_locals hybrid_bit_one_final)(fun _=>pass_arm).
Proof.
  split; apply(proj2 recursive_execution_is_sound);
    [exact zero_call_has_a_full_scoped_execution|exact one_call_has_a_full_scoped_execution].
Qed.
Example outer_values_survive_the_scopes :
  wmem(restored_locals hybrid_bit_zero_final)1=Some(0,Some 22) /\
  wmem(restored_locals hybrid_bit_one_final)1=Some(0,Some 11) /\
  wmem(restored_locals hybrid_bit_one_final)2=None /\wmem(restored_locals hybrid_bit_one_final)3=None.
Proof. repeat split; reflexivity. Qed.

Definition uninitialized_local := LLocal 70 3 0
  (LConditional(CAtom(ELocal 3 0))(LProgram PSkip)(LProgram PSkip)).
Local Transparent exec_lexical.
Definition bad_local_attempt := exec_lexical no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 stack_entry uninitialized_local 0[](fun _=>pass_arm).
Definition bad_local_log := Eval cbv in snd bad_local_attempt.
Example local_read_generates_a_vc : fst bad_local_attempt=true /\length bad_local_log=1.
Proof. split; reflexivity. Qed.
Theorem recursive_uninitialized_read_is_rejected : ~log_valid no_pred parameter_nl bad_local_log.
Proof.
  intro Valid.
  assert(models no_pred parameter_nl stack_rho entered entered_world)as Model.
  { destruct entered_model as[H[O[E[P N]]]]. split; [exact H|]. split; [exact O|]. split; [exact E|]. split; [exact P|constructor]. }
  pose proof(Forall_inv Valid stack_rho entered_world Model)as[_[_[v Mem]]]; discriminate.
Qed.
Definition saturated_world := World(fun _=>Some(0,None))(fun _=>True)(fun _=>None).
Theorem arbitrary_worlds_do_not_guarantee_a_fresh_slot : ~exists a,stack_fresh saturated_world a.
Proof. intros[a[_[Absent _]]]; discriminate. Qed.
Theorem saturated_world_is_not_finite : ~finite_world saturated_world.
Proof. intros[b Bound]; destruct(Bound b(Nat.le_refl b))as[Absent Own]; discriminate. Qed.

(* Both branches of the NEW recursive conditional execute local scopes. *)
Definition call_only := PCall 10 40[CAtom(EValue(Lit 1))]3 0.
Definition scoped_call_branches := LSequence(LProgram call_only)local_branches.
Definition scoped_call_attempt := exec_lexical no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 hybrid_caller_state scoped_call_branches 0[](fun _=>pass_arm).
Definition scoped_call_log := Eval cbv in snd scoped_call_attempt.
Example scoped_call_actual_log : scoped_call_attempt=(true,scoped_call_log) /\length scoped_call_log=6.
Proof. split; reflexivity. Qed.
Lemma scoped_call_log_valid : log_valid no_pred parameter_nl scoped_call_log.
Proof. do 6(constructor; [ordinary_vc|]); constructor. Qed.
Local Opaque exec_lexical.
Theorem scoped_call_branches_sound : lexical_result no_pred parameter_nl hybrid_bit_impl(fun _=>0)caller_world 0 scoped_call_branches(fun _=>pass_arm).
Proof.
  eapply(@exec_lexical_sound scoped_call_branches no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0
    hybrid_caller_state caller_world(fun _=>0)0[](fun _=>pass_arm)scoped_call_log).
  - exact checked_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - intros z H; contradiction.
  - exact caller_finite.
  - intro next; exact pass_arm_preserves.
  - exact(proj1 scoped_call_actual_log).
  - exact scoped_call_log_valid.
Qed.
Definition restored_single w := released_world(first_local w)2(wenv w).
Theorem zero_takes_the_single_scope_branch : lexical_runs hybrid_bit_impl(fun _=>0)caller_world scoped_call_branches
  (restored_single hybrid_bit_zero_world).
Proof.
  eapply LR_sequence with(middle:=hybrid_bit_zero_world).
  - apply LR_program; eapply PR_call with(values:=[1])(address:=1)(result:=0)(middle:=written_world caller_world 1 0 1).
    + constructor; [constructor; constructor|constructor].
    + reflexivity.
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [left; reflexivity|].
      econstructor; [reflexivity|discriminate|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply LR_false.
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + eapply LR_local with(address:=2)(entered:=first_local hybrid_bit_zero_world)(middle:=first_local hybrid_bit_zero_world).
      * constructor; split; [discriminate|]. split; [reflexivity|intro Eq; discriminate].
      * constructor; constructor.
      * econstructor; [right; reflexivity|discriminate|reflexivity].
Qed.
Theorem one_takes_the_nested_scope_branch : lexical_runs hybrid_bit_impl(fun _=>0)caller_world scoped_call_branches
  (restored_locals hybrid_bit_one_world).
Proof.
  eapply LR_sequence with(middle:=hybrid_bit_one_world).
  - apply LR_program; eapply PR_call with(values:=[1])(address:=1)(result:=1)(middle:=written_world caller_world 1 0 2).
    + constructor; [constructor; constructor|constructor].
    + reflexivity.
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
      econstructor; [reflexivity|discriminate|reflexivity].
    + econstructor; [reflexivity|discriminate|reflexivity].
  - eapply LR_true with(v:=1).
    + constructor; econstructor; [reflexivity|reflexivity|discriminate|reflexivity].
    + discriminate.
    + apply nested_locals_run.
      * split; [discriminate|]. split; [reflexivity|intro Eq; discriminate].
      * split; [discriminate|]. split; [reflexivity|intros[Eq|Eq]; discriminate].
Qed.
Theorem both_recursive_branches_are_modeled :
  program_post no_pred parameter_nl(fun _=>0)0(restored_single hybrid_bit_zero_world)(fun _=>pass_arm) /\
  program_post no_pred parameter_nl(fun _=>0)0(restored_locals hybrid_bit_one_world)(fun _=>pass_arm).
Proof.
  split; apply(proj2 scoped_call_branches_sound);
    [exact zero_takes_the_single_scope_branch|exact one_takes_the_nested_scope_branch].
Qed.
