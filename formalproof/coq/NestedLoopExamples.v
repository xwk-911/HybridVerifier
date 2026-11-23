From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedSupport ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS ProgramExec HybridContracts HybridProgram
  DeclarationCPS ScopeExitCPS ScopedProgram LoopBodyInterface RecursiveLoopPrefixes StructuredProgram StructuredLoop
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples.
Import ListNotations.
Definition empty_loop_config : loop_configuration := fun _ _=>
  LoopConfig(fun _=>false)(fun _=>false)(fun _=>false)current_cell_plan.
Definition inner_body := lift_lexical scoped_iteration.
Definition inner_loop := SWhile 20 storage_invariant loop_guard inner_body.
Definition outer_body := SSequence inner_loop(SProgram one_iteration).
Definition outer_loop := SWhile 9 storage_invariant loop_guard outer_body.
Definition nested_program := SSequence outer_loop(SProgram tail_program).
Definition nested_attempt := exec_structured no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
  hybrid_caller_state nested_program 0[](fun _=>pass_arm).
Definition nested_log := Eval cbv in snd nested_attempt.
Example actual_nested_log : nested_attempt=(true,nested_log).
Proof. vm_compute; reflexivity. Qed.
Example nested_log_length : length nested_log=34.
Proof. reflexivity. Qed.
Lemma nested_log_valid : log_valid no_pred parameter_nl nested_log.
Proof.
  do 34(constructor; [first[solve[ordinary_vc]|solve[current_formula]|
    solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Heap a Ho)]]|]); constructor.
Qed.
Local Opaque exec_structured.

(* Concrete traces exercise both loops, not merely false entry guards. *)
Fixpoint inner_repeats w count := match count with 0=>w|S k=>next_scoped_world(inner_repeats w k)1 end.
Definition inner_exit w count := next_scoped_world(inner_repeats w count)0.
Lemma inner_repeats_shape w value count : scoped_shape w value ->
  scoped_shape(inner_repeats w count)(if Nat.eqb count 0 then value else 1).
Proof. intro Shape; induction count; [exact Shape|apply next_scoped_shape with(value:=if Nat.eqb count 0 then value else 1); exact IHcount]. Qed.
Lemma inner_prefix w value count : scoped_shape w value ->value<>0 ->
  body_prefix(fun rho w after=>structured_runs hybrid_bit_impl rho w inner_body after)(fun _=>0)loop_guard w count(inner_repeats w count).
Proof.
  intros Shape NZ; induction count; [constructor|].
  pose proof(inner_repeats_shape w value count Shape)as Shape1; pose proof Shape1 as[Env[Own[Mem Rest]]].
  eapply BP_step with(value:=if Nat.eqb count 0 then value else 1).
  - exact IHcount.
  - constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
  - destruct(Nat.eqb count 0); [exact NZ|discriminate].
  - apply lifted_run; apply scoped_step with(value:=if Nat.eqb count 0 then value else 1); [exact Shape1|right; reflexivity].
Qed.
Theorem inner_loop_can_run_arbitrarily w value count : scoped_shape w value ->value<>0 ->
  structured_runs hybrid_bit_impl(fun _=>0)w inner_loop(inner_exit w count).
Proof.
  intros Shape NZ; pose proof(inner_repeats_shape w value count Shape)as Shape1; pose proof Shape1 as[Env[Own[Mem Rest]]].
  apply prefix_exit_is_while_run with(count:=S count).
  - eapply BP_step with(value:=if Nat.eqb count 0 then value else 1).
    + exact(inner_prefix w value count Shape NZ).
    + constructor; econstructor; [exact Env|exact Own|discriminate|exact Mem].
    + destruct(Nat.eqb count 0); [exact NZ|discriminate].
    + apply lifted_run; apply scoped_step with(value:=if Nat.eqb count 0 then value else 1); [exact Shape1|left; reflexivity].
  - destruct(next_scoped_shape _ _ 0 Shape1)as[E[O[M R]]].
    constructor; econstructor; [exact E|exact O|discriminate|exact M].
Qed.
Lemma inner_exit_shape w value count : scoped_shape w value ->scoped_shape(inner_exit w count)0.
Proof. intro Shape; apply next_scoped_shape with(value:=if Nat.eqb count 0 then value else 1),inner_repeats_shape,Shape. Qed.
Definition call_world w result := written_world(written_world w 1 0(S result))1 0 result.
Lemma call_world_shape w value result : scoped_shape w value ->scoped_shape(call_world w result)result.
Proof. intros[E[O[M[M2[M3[N2 N3]]]]]]; split; [exact E|]. split; [exact O|]. split; [reflexivity|]. split; [exact M2|]. split; [exact M3|auto]. Qed.
Lemma actual_bit_call w value result : scoped_shape w value ->(result=0 \/result=1) ->
  structured_runs hybrid_bit_impl(fun _=>0)w(SProgram one_iteration)(call_world w result).
Proof.
  intros[E[O[M Rest]]]Bit; constructor; eapply PR_call with(values:=[1])(address:=1)(result:=result)(middle:=written_world w 1 0(S result)).
  - constructor; [constructor; constructor|constructor].
  - exact E.
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [exact Bit|]. econstructor; [exact O|discriminate|exact M].
  - econstructor; [exact O|discriminate|reflexivity].
Qed.
Definition outer_round w count result := call_world(inner_exit w count)result.
Lemma outer_round_shape w value count result : scoped_shape w value ->scoped_shape(outer_round w count result)result.
Proof. intro Shape; apply call_world_shape with(value:=0),inner_exit_shape with(value:=value),Shape. Qed.
Lemma outer_round_run w value count result : scoped_shape w value ->value<>0 ->(result=0 \/result=1) ->
  structured_runs hybrid_bit_impl(fun _=>0)w outer_body(outer_round w count result).
Proof.
  intros Shape NZ Bit; eapply SR_sequence with(middle:=inner_exit w count).
  - eapply inner_loop_can_run_arbitrarily; eassumption.
  - apply actual_bit_call with(value:=0); [apply inner_exit_shape with(value:=value),Shape|exact Bit].
Qed.
Fixpoint outer_repeats inner_count outer_count := match outer_count with
  | 0=>caller_world |S k=>outer_round(outer_repeats inner_count k)inner_count 1 end.
Lemma outer_repeats_shape inner_count count : scoped_shape(outer_repeats inner_count count)(if Nat.eqb count 0 then 7 else 1).
Proof. induction count; [exact caller_shape|apply outer_round_shape with(value:=if Nat.eqb count 0 then 7 else 1),IHcount]. Qed.
Lemma outer_prefix inner_count count :
  body_prefix(fun rho w after=>structured_runs hybrid_bit_impl rho w outer_body after)(fun _=>0)loop_guard caller_world
    count(outer_repeats inner_count count).
Proof.
  induction count; [constructor|]. pose proof(outer_repeats_shape inner_count count)as Shape; pose proof Shape as[E[O[M Rest]]].
  eapply BP_step with(value:=if Nat.eqb count 0 then 7 else 1).
  - exact IHcount.
  - constructor; econstructor; [exact E|exact O|discriminate|exact M].
  - destruct(Nat.eqb count 0); discriminate.
  - apply outer_round_run with(value:=if Nat.eqb count 0 then 7 else 1); [exact Shape|destruct(Nat.eqb count 0); discriminate|right; reflexivity].
Qed.
Theorem both_loops_can_iterate inner_count outer_count :
  structured_runs hybrid_bit_impl(fun _=>0)caller_world outer_loop
    (outer_round(outer_repeats inner_count outer_count)inner_count 0).
Proof.
  pose proof(outer_repeats_shape inner_count outer_count)as Shape; pose proof Shape as[E[O[M Rest]]].
  apply prefix_exit_is_while_run with(count:=S outer_count).
  - eapply BP_step with(value:=if Nat.eqb outer_count 0 then 7 else 1).
    + exact(outer_prefix inner_count outer_count).
    + constructor; econstructor; [exact E|exact O|discriminate|exact M].
    + destruct(Nat.eqb outer_count 0); discriminate.
    + apply outer_round_run with(value:=if Nat.eqb outer_count 0 then 7 else 1); [exact Shape|destruct(Nat.eqb outer_count 0); discriminate|left; reflexivity].
  - destruct(outer_round_shape _ _ inner_count 0 Shape)as[E1[O1[M1 R1]]].
    constructor; econstructor; [exact E1|exact O1|discriminate|exact M1].
Qed.
Definition nested_exit inner_count outer_count := outer_round(outer_repeats inner_count outer_count)inner_count 0.
Theorem complete_nested_execution inner_count outer_count :
  structured_runs hybrid_bit_impl(fun _=>0)caller_world nested_program(written_world(nested_exit inner_count outer_count)1 0 42).
Proof.
  eapply SR_sequence; [exact(both_loops_can_iterate inner_count outer_count)|].
  pose proof(outer_round_shape _ _ inner_count 0(outer_repeats_shape inner_count outer_count))as[E[O[M Rest]]].
  constructor; constructor; exists 1,42; split; [constructor; exact E|]. split; [constructor; constructor|].
  econstructor; [exact O|discriminate|exact M].
Qed.

Local Transparent exec_structured.
Definition bad_nested_program := SSequence outer_loop
  (SProgram(PAssign 20(DerefLvalue(CAtom(EValue(Lit 0))))(CAtom(EValue(Lit 42)))0)).
Definition bad_nested_attempt := exec_structured no_pred parameter_nl(fun _ _=>false)no_solver
  empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hybrid_bit_specs 0 empty_loop_config
  hybrid_caller_state bad_nested_program 0[](fun _=>pass_arm).
Definition nested_before_tail := Eval cbv in skipn 2 nested_log.
Example nested_bad_tail_keeps_checks : bad_nested_attempt=(true,[bad_tail_vc;bad_tail_vc]++nested_before_tail).
Proof. vm_compute; reflexivity. Qed.
Local Opaque exec_structured bad_nested_attempt.
Theorem nested_bad_tail_rejected : ~log_valid no_pred parameter_nl(snd bad_nested_attempt).
Proof.
  rewrite nested_bad_tail_keeps_checks; intro Valid.
  pose proof(@Forall_inv hybrid_vc(vc_valid no_pred parameter_nl)bad_tail_vc(bad_tail_vc::nested_before_tail)Valid)as First.
  destruct(First(fun _=>0)hybrid_bit_zero_world zero_exit_model)as[p[Sub[Nonzero Rest]]]; apply Nonzero; reflexivity.
Qed.
