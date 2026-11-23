From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume StorageConsume ResourceProduction QuantifiedAssertions QuantifiedControl QuantifiedSupport ProductionBinders MemoryFrame WriteCPS
  ReturnCall AssignmentCPS SourceCall ProgramExec HybridContracts HybridProgram GuardedInvariant Havoc HavocExit LoopAfter LocalFrame
  DeclarationCPS ScopeExitCPS ScopedProgram ScopedSoundness LoopBodyInterface RecursiveLoopPrefixes LoopPrefixes
  SourceExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples
  LoopPrefixExamples SourceLoopExamples StackExamples ScopedExamples.
Import ListNotations.

(* while(x) { {int x; {int x;}} x=chooseBit(&x); } x=42;
   Each iteration creates and releases two shadowing local slots. *)
Definition scoped_iteration := LSequence nested_locals(LProgram one_iteration).
Definition scoped_runner := lexical_body no_pred parameter_nl(fun _ _=>false)no_solver empty_write_updater empty_call_updater
  empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 scoped_iteration.
Definition scoped_loop_attempt := exec_loop_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)(fun _=>false)(fun _=>false)current_cell_plan 9 scoped_runner
  hybrid_caller_state storage_invariant loop_guard 0[]after_cont.
Definition scoped_loop_log := Eval cbv in snd scoped_loop_attempt.
Example actual_scoped_loop_log : scoped_loop_attempt=(true,scoped_loop_log) /\length scoped_loop_log=18.
Proof. split; reflexivity. Qed.

Lemma first_formula s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC 0 s(assertion_goal no_pred(QExists(QAtom(QData(QFree(Lit 1))0(Some(QBound 0))))))).
Proof.
  intros Member rho w Model.
  destruct(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub Stored]].
  exists p; split; [exact Sub|exists(denote rho v); exact Stored].
Qed.
Lemma first_invariant s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC 0 s(hybrid_goal no_pred parameter_nl storage_invariant)).
Proof.
  intros Member rho w Model.
  pose proof(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as R.
  destruct R as[p[Sub Stored]].
  exists p; split; [exact Sub|]. split.
  - exact(@first_cell_read rho s w(Lit 1)0 v Model Member).
  - exists(denote rho v); exact Stored.
Qed.
Lemma first_storage s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
  vc_valid no_pred parameter_nl(HVC 0 s(cell_goal no_pred(Cell(Lit 1)0(Some v)))).
Proof. intros Member rho w Model; exact(@snapshot_resource_holds no_pred parameter_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member)). Qed.
Ltac current_formula := lazymatch goal with
  |- vc_valid _ _ (HVC _ ?s _) =>let hs:=eval cbv in(h s)in
    lazymatch hs with Storage(Cell(Lit 1)0(Some ?v))::_ =>
      first[exact(first_storage s v(or_introl eq_refl))|exact(first_formula s v(or_introl eq_refl))|exact(first_invariant s v(or_introl eq_refl))]end end.
Lemma scoped_loop_log_valid : log_valid no_pred parameter_nl scoped_loop_log.
Proof.
  do 18(constructor; [first[solve[ordinary_vc]|solve[current_formula]|solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Local Opaque exec_lexical exec_loop_with.

Lemma lexical_environment impl rho before body after : calls_preserve_environment impl ->
  lexical_runs impl rho before body after ->wenv after=wenv before.
Proof.
  intros Calls Run; induction Run.
  - eapply body_preserves_environment; eassumption.
  - congruence.
  - exact IHRun.
  - exact IHRun.
  - inversion H0; reflexivity.
Qed.
Lemma scoped_prefix_environment count after :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count after ->
  wenv after 3=Some 1.
Proof.
  intro Prefix; induction Prefix; [reflexivity|].
  rewrite(@lexical_environment hybrid_bit_impl(fun _=>0)before scoped_iteration after bit_calls_preserve_environment H1); exact IHPrefix.
Qed.
Lemma scoped_seed_realizes count reached :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count reached ->
  seed_realizes no_pred parameter_nl(fun _=>0)0
    (fst(loop_seed(fun _=>false)(fun _=>false)hybrid_caller_state 0))
    (snd(loop_seed(fun _=>false)(fun _=>false)hybrid_caller_state 0))reached.
Proof.
  intro Prefix; exists(fun _=>0); split; [intros z H; lia|]. split; [lia|]. split.
  - apply base_model; exact(scoped_prefix_environment count reached Prefix).
  - split; [split; [constructor|reflexivity]|intros z H; contradiction].
Qed.
Theorem all_scoped_iterations_are_safe count reached :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count reached ->
  cutpoint no_pred parameter_nl(fun _=>0)storage_invariant loop_guard reached /\
  forall value,cevaluates(fun _=>0)reached loop_guard value ->value<>0 ->lexical_safe hybrid_bit_impl(fun _=>0)reached scoped_iteration.
Proof.
  apply(@source_prefixes_with no_pred parameter_nl(fun _=>0)(fun _ _=>false)no_solver 9
    (fun _=>false)(fun _=>false)(fun _=>false)current_cell_plan scoped_runner(lexical_vars hybrid_bit_specs scoped_iteration)
    (fun rho w=>lexical_safe hybrid_bit_impl rho w scoped_iteration)(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)
    hybrid_caller_state caller_world storage_invariant loop_guard 0[]after_cont scoped_loop_log).
  - exact no_solver_sound.
  - intros p args Accepted; discriminate.
  - exact current_cell_plan_scoped.
  - apply lexical_body_keeps_log.
  - apply lexical_body_sound; exact checked_interfaces.
  - apply lexical_body_agrees.
  - intros before after Fin Run; eapply lexical_finite; [exact bit_calls_are_finite|exact Run|exact Fin].
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros z H; contradiction.
  - exact caller_finite.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros z H; contradiction.
  - intros next out ll v H; apply exec_hybrid_program_keeps_log; [intros n st l vc Member; exact Member|exact H].
  - exact scoped_seed_realizes.
  - exact(proj1 actual_scoped_loop_log).
  - exact scoped_loop_log_valid.
Qed.

Definition scoped_body_log := Eval cbv in snd(check_framed_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)current_cell_plan scoped_runner loop_base storage_invariant loop_guard 0[]).
Example actual_scoped_exit_reconstruction :
  produce_exit_guarded no_solver exit_base storage_invariant loop_guard 1(entry_log++scoped_body_log)after_cont=(true,scoped_loop_log).
Proof. reflexivity. Qed.
Theorem every_scoped_exit_reaches_tail count after :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count after ->
  cevaluates(fun _=>0)after loop_guard 0 ->program_post no_pred parameter_nl(fun _=>0)1 after after_cont.
Proof.
  intros Prefix Guard.
  destruct(proj1(all_scoped_iterations_are_safe count after Prefix))as[Fin[Eval[pc[Sub Inv]]]].
  eapply(@produce_exit_guarded_sound no_pred parameter_nl(fun _=>0)no_solver exit_base after storage_invariant loop_guard
    1(fun _=>False)pc(entry_log++scoped_body_log)after_cont scoped_loop_log).
  - exact no_solver_sound.
  - apply exit_base_model; exact(scoped_prefix_environment count after Prefix).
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
  - intros next out ll v H; apply exec_hybrid_program_keeps_log; [intros n st l vc Member; exact Member|exact H].
  - exact actual_scoped_exit_reconstruction.
  - exact scoped_loop_log_valid.
Qed.
Theorem every_scoped_exit_has_safe_tail count after :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count after ->
  cevaluates(fun _=>0)after loop_guard 0 ->
  program_result no_pred parameter_nl hybrid_bit_impl(fun _=>0)after 1 tail_program(fun _=>pass_arm).
Proof.
  intros Prefix Guard.
  destruct(every_scoped_exit_reaches_tail count after Prefix Guard)as[rho1[next[out[ll[lf[A[Le[M[W[B[Run[Vl Vf]]]]]]]]]]]].
  apply(@hybrid_result_rebase hybrid_bit_specs no_pred parameter_nl hybrid_bit_impl(fun _=>0)rho1 after 1 next tail_program
    (fun _=>pass_arm)A Le ltac:(intros x H; contradiction)).
  eapply(@exec_hybrid_program_sound tail_program no_pred parameter_nl hybrid_bit_impl(fun _ _=>false)no_solver
    empty_write_updater empty_call_updater hybrid_bit_specs 0 out after rho1 next ll(fun _=>pass_arm)lf).
  - exact hybrid_bit_interfaces.
  - exact M.
  - exact W.
  - exact B.
  - intros x H; contradiction.
  - intros n st l vc Member; exact Member.
  - exact Run.
  - exact Vf.
Qed.

(* Concrete traces rule out a vacuous proof over unreachable body cutpoints.
   Slots 2 and 3 are allocated afresh and released on EVERY iteration. *)
Definition next_scoped_world w result := written_world(written_world(restored_locals w)1 0(S result))1 0 result.
Definition scoped_shape w value := wenv w 3=Some 1 /\wperm w 1 /\wmem w 1=Some(0,Some value) /\
  wmem w 2=None /\wmem w 3=None /\~wperm w 2 /\~wperm w 3.
Lemma caller_shape : scoped_shape caller_world 7.
Proof. repeat split; try reflexivity; intros Eq; discriminate. Qed.
Lemma next_scoped_shape w value result : scoped_shape w value ->scoped_shape(next_scoped_world w result)result.
Proof.
  intros[Env[Own[Mem[M2[M3[N2 N3]]]]]]; unfold scoped_shape,next_scoped_world,restored_locals,second_local,first_local; cbn.
  split; [exact Env|]. split.
  - split; [split; [left; left; exact Own|discriminate]|discriminate].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; intros[[O Ne3]Ne2]; [exact(Ne2 eq_refl)|exact(Ne3 eq_refl)].
Qed.
Lemma scoped_step w value result : scoped_shape w value ->(result=0 \/result=1) ->
  lexical_runs hybrid_bit_impl(fun _=>0)w scoped_iteration(next_scoped_world w result).
Proof.
  intros Shape Bit; destruct Shape as[Env[Own[Mem[M2[M3[N2 N3]]]]]].
  eapply LR_sequence with(middle:=restored_locals w).
  - apply nested_locals_run.
    + split; [discriminate|auto].
    + split; [discriminate|]. split; [exact M3|intros[O|Eq]; [exact(N3 O)|discriminate]].
  - constructor; eapply PR_call with(values:=[1])(address:=1)(result:=result)
      (middle:=written_world(restored_locals w)1 0(S result)).
    + constructor; [constructor; constructor|constructor].
    + exact Env.
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [exact Bit|].
      econstructor.
      * split; [split; [left; left; exact Own|discriminate]|discriminate].
      * discriminate.
      * exact Mem.
    + econstructor.
      * split; [split; [left; left; exact Own|discriminate]|discriminate].
      * discriminate.
      * reflexivity.
Qed.
Fixpoint repeated_scopes count := match count with 0=>caller_world|S k=>next_scoped_world(repeated_scopes k)1 end.
Lemma repeated_scopes_shape count : scoped_shape(repeated_scopes count)(if Nat.eqb count 0 then 7 else 1).
Proof. induction count; [exact caller_shape|apply next_scoped_shape with(value:=if Nat.eqb count 0 then 7 else 1); exact IHcount]. Qed.
Theorem arbitrarily_many_scoped_iterations count :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world count(repeated_scopes count).
Proof.
  induction count; [constructor|]. pose proof(repeated_scopes_shape count)as Shape.
  pose proof Shape as[Env[Own[Mem Rest]]].
  eapply BP_step with(value:=if Nat.eqb count 0 then 7 else 1).
  - exact IHcount.
  - constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
  - destruct(Nat.eqb count 0); discriminate.
  - apply scoped_step with(value:=if Nat.eqb count 0 then 7 else 1); [exact Shape|right; reflexivity].
Qed.
Theorem every_scoped_prefix_can_exit count :
  body_prefix(fun rho w after=>lexical_runs hybrid_bit_impl rho w scoped_iteration after)(fun _=>0)loop_guard caller_world
    (S count)(next_scoped_world(repeated_scopes count)0) /\
  cevaluates(fun _=>0)(next_scoped_world(repeated_scopes count)0)loop_guard 0.
Proof.
  pose proof(repeated_scopes_shape count)as Shape; pose proof Shape as[Env[Own[Mem Rest]]]. split.
  - eapply BP_step with(value:=if Nat.eqb count 0 then 7 else 1).
    + exact(arbitrarily_many_scoped_iterations count).
    + constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
    + destruct(Nat.eqb count 0); discriminate.
    + apply scoped_step with(value:=if Nat.eqb count 0 then 7 else 1); [exact Shape|left; reflexivity].
  - destruct(next_scoped_shape _ _ 0 Shape)as[E[O[M Rest1]]].
    constructor; econstructor; [exact E|exact O|discriminate|exact M].
Qed.

Local Transparent exec_loop_with exec_lexical.
Definition bad_scoped_loop := exec_loop_with no_pred parameter_nl(fun _ _=>false)no_solver
  (fun _=>false)(fun _=>false)(fun _=>false)current_cell_plan 9 scoped_runner
  hybrid_caller_state storage_invariant loop_guard 0[]bad_tail.
Example bad_scoped_loop_keeps_the_tail_checks :
  bad_scoped_loop=(true,[bad_tail_vc;bad_tail_vc]++entry_log++scoped_body_log).
Proof. vm_compute; reflexivity. Qed.
Local Opaque exec_loop_with exec_lexical bad_scoped_loop.
Theorem bad_scoped_tail_is_rejected : ~log_valid no_pred parameter_nl(snd bad_scoped_loop).
Proof.
  rewrite bad_scoped_loop_keeps_the_tail_checks; intro Valid.
  pose proof(@Forall_inv hybrid_vc(vc_valid no_pred parameter_nl)bad_tail_vc
    (bad_tail_vc::entry_log++scoped_body_log)Valid)as First.
  destruct(First(fun _=>0)hybrid_bit_zero_world zero_exit_model)as[p[Sub[Nonzero Rest]]].
  apply Nonzero; reflexivity.
Qed.
