From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedControl QuantifiedSupport
  ResourceProduction ProductionBinders MemoryFrame WriteCPS ReturnCall AssignmentCPS ConsumeBounds SourceCall ProgramExec
  HybridContracts HybridProgram GuardedInvariant LoopBackedge LoopControl Havoc HavocExit LoopAfter SourceLoop
  DeclarationCPS FiniteExecution LoopPrefixes LoopBodyInterface RecursiveLoopPrefixes
  SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples LoopBackedgeExamples LoopEntryExamples LoopPrefixExamples
  SourceLoopExamples ScopedExamples ScopedLoopExamples MixedAssertions MixedMatching MixedProgram MixedProgramExamples MixedLoopRules MixedLoopPrefixes.
From HybridQCP Require Import HybridContractsExamples MixedConsumeCPS MixedExternalCall MixedTree EffectAnalysis FootprintExamples PrecisionExample StorageExamples MixedLoopExamples.
From HybridQCP Require Import GroundChecker MixedGuardedExit MixedTemplateCall MixedCallBoundary HybridCallBoundary HybridSourceCall WriteBounds CallBounds TemplateCall.
Import ListNotations.
Definition external_state := State(Snapshot true[][private_cell;Storage choice_cell][][(3,Lit 1)][])[].
Definition external_program := PCall 10 40 [CAtom(EValue(Lit 1))] 3 0.
Definition external_keep (r:resource) := match r with
 | Storage(Cell (Lit a) _ _)=>Nat.eqb a 1
 | _=>false end.
Definition external_selected := select_havoc no_solver external_state(effect_hints external_program).
Definition external_plan : plan_selector := fun _ _ _=>PlanAtom.
Definition external_tail (_:nat) s log := consume_mixed no_pred parameter_nl(fun _ _=>false)no_solver
 (fun _=>false) 20 s (HPhi(QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))) PlanAtom log pass_arm.
Definition external_runner := mixed_program_body no_pred parameter_nl(fun _ _=>false)no_solver
 empty_write_updater empty_call_updater mixed_bit_specs 0 external_program.
Definition external_attempt := mixed_exec_loop_with no_pred parameter_nl(fun _ _=>false)no_solver
 external_keep(fun _=>false)external_selected external_plan 9 external_runner
 external_state(HPhi QEmp)loop_guard 0[]external_tail.
Definition external_log := Eval cbv in snd external_attempt.
Example external_symbolic_accepts : external_attempt=(true,external_log).
Proof. reflexivity. Qed.



Lemma external_initial_model rho : models no_pred parameter_nl rho external_state frame_world.
Proof.
  split.
  - exists(union_perm one two); split; [intros a H; exact H|].
    exists one,two; split; [exact one_two_disjoint|]. split; [intro a; reflexivity|].
    split; [exact A_one|]. exists two,(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split; [exact B_two|intros a F; contradiction].
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Definition external_middle := written_world(written_world frame_world 2 0 0)1 0 1.
Definition external_final := written_world external_middle 1 0 0.
Lemma external_actual_call : external_bit_impl 40 [1] frame_world 0 external_middle.
Proof.
  exists(written_world frame_world 2 0 0); split.
  - right; econstructor; [right; reflexivity|discriminate|reflexivity].
  - split; [reflexivity|]. exists 1,[]; split; [reflexivity|].
    split; [left; reflexivity|]. econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma external_actual_body rho : program_runs external_bit_impl rho frame_world external_program external_final.
Proof.
  eapply PR_call with(values:=[1])(address:=1)(result:=0)(middle:=external_middle).
  - constructor; [constructor; constructor|constructor].
  - reflexivity.
  - exact external_actual_call.
  - econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma external_actual_loop rho : mixed_tree_runs external_bit_impl rho frame_world
  (MWhile 9 (HPhi QEmp) loop_guard(MProgram external_program))external_final.
Proof.
  eapply MR_while_true with(v:=7)(middle:=external_final).
  - constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
  - discriminate.
  - constructor; apply external_actual_body.
  - constructor; constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
Qed.
Theorem external_actual_exit_changes_unlisted_cell :
  wmem frame_world 2=Some(0,Some 9) /\ wmem external_final 2=Some(0,Some 0).
Proof. split; reflexivity. Qed.
Theorem external_candidate_is_rejected : ~log_valid no_pred parameter_nl external_log.
Proof.
  intro Valid; inversion Valid as[|vc rest First Tail]; subst.
  specialize(First (fun _=>0) frame_world (external_initial_model(fun _=>0))).
  change(cevaluates(fun _=>0)frame_world loop_guard 0)in First.
  assert(cevaluates(fun _=>0)frame_world loop_guard 7)as Actual.
  { constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity]. }
  pose proof(cevaluates_deterministic First Actual); discriminate.
Qed.

Example external_precise_body_fails_with_no_solver :
 let '(seed,next):=loop_seed external_keep external_selected external_state 0 in
 fst(mixed_check_framed_with no_pred parameter_nl(fun _ _=>false)no_solver
   (fun _=>false)external_plan external_runner seed(HPhi QEmp)loop_guard next[])=false.
Proof. reflexivity. Qed.

(* Same source loop and concrete implementation, now with a proved checker
   that recognizes constant addresses. *)
Definition external_ground_tail (_:nat) s log := consume_mixed no_pred parameter_nl(fun _ _=>false)ground_checker
 (fun _=>false) 20 s (HPhi(QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))) PlanAtom log pass_arm.
Definition external_ground_runner := mixed_program_body no_pred parameter_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater mixed_bit_specs 0 external_program.
Definition external_ground_attempt := mixed_exec_loop_with no_pred parameter_nl(fun _ _=>false)ground_checker
 external_keep(fun _=>false)external_selected external_plan 9 external_ground_runner
 external_state(HPhi QEmp)loop_guard 0[]external_ground_tail.
Definition external_ground_log := Eval cbv in snd external_ground_attempt.
Example external_ground_symbolic_accepts : external_ground_attempt=(true,external_ground_log).
Proof. reflexivity. Qed.
Example external_ground_body_succeeds :
 let '(seed,next):=loop_seed external_keep external_selected external_state 0 in
 fst(mixed_check_framed_with no_pred parameter_nl(fun _ _=>false)ground_checker
   (fun _=>false)external_plan external_ground_runner seed(HPhi QEmp)loop_guard next[])=true.
Proof. reflexivity. Qed.

(* The local address is never an argument of this call. Its private region
   is protected by the implementation; only the caller's return write changes it. *)
Definition hidden_nl : nl_interpretation := fun _ _ w=>wperm w 1.
Definition hidden_contract := HNL 0 [] QEmp.
Definition hidden_private (_:list nat)(_:world) : permission := fun a=>a=1.
Definition hidden_impl : function_semantics := fun _ _ before result after=>
  result=0 /\ (after=before \/ concrete_write before 2 0 0 after).
Definition hidden_specs : mixed_specification_table := fun _=>MixedFunctionSpec
 hidden_contract hidden_contract external_plan(fun _ _=>external_keep)hidden_private.
Lemma hidden_declared fn : mixed_declared_contract no_pred hidden_nl hidden_impl fn
 hidden_private hidden_contract hidden_contract.
Proof.
 intros rho args before pc kind Sub[Kind[Own Empty]]; subst kind; split.
 - exists 0,before; split; [reflexivity|left; reflexivity].
 - intros v after[Result[Same|Write]]; subst v.
   + subst after; exists(fun _=>False); split.
     * constructor; [intros a H; reflexivity|intros z ->; exact Own|reflexivity].
     * repeat split; try assumption; intros a F; contradiction.
   + inversion Write; subst after; exists(fun _=>False); split.
     * constructor.
       -- intros z ->; reflexivity.
       -- intros z ->; exact Own.
       -- reflexivity.
     * repeat split; try assumption; intros z F; contradiction.
Qed.
Lemma hidden_interfaces : mixed_interfaces no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater hidden_specs hidden_impl.
Proof.
 constructor.
 - exact ground_checker_sound.
 - intros id args E; discriminate.
 - intros id args; apply emp_local.
 - apply empty_write_updater_sound.
 - exact empty_write_updater_scoped.
 - apply empty_call_updater_sound.
 - exact empty_call_updater_scoped.
 - exact hidden_declared.
 - intros fn s args n Bs Ba z H; contradiction.
 - intros fn s args rho w n M Bs Ba rho' Agree r p Kept Meaning a Owned.
   destruct r as[[address T value]|id terms]; [|discriminate].
   destruct address; try discriminate; apply Nat.eqb_eq in Kept; subst n0.
   destruct value; cbn in Meaning; destruct Meaning as[N[V Foot]]; apply Foot,Owned.
Qed.
Definition hidden_program := PCall 10 40 [] 3 0.
Definition hidden_selected := select_havoc ground_checker external_state(effect_hints hidden_program).
Definition hidden_runner := mixed_program_body no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater hidden_specs 0 hidden_program.
Definition hidden_tail (_:nat) s log := consume_mixed no_pred hidden_nl(fun _ _=>false)ground_checker
 (fun _=>false) 20 s (HPhi(QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))) PlanAtom log pass_arm.
Definition hidden_attempt := mixed_exec_loop_with no_pred hidden_nl(fun _ _=>false)ground_checker
 external_keep(fun _=>false)hidden_selected external_plan 9 hidden_runner
 external_state(HPhi QEmp)loop_guard 0[]hidden_tail.
Definition hidden_log := Eval cbv in snd hidden_attempt.
Example hidden_symbolic_accepts : hidden_attempt=(true,hidden_log).
Proof. reflexivity. Qed.
Example hidden_precise_body_succeeds :
 let '(seed,next):=loop_seed external_keep hidden_selected external_state 0 in
 fst(mixed_check_framed_with no_pred hidden_nl(fun _ _=>false)ground_checker
   (fun _=>false)external_plan hidden_runner seed(HPhi QEmp)loop_guard next[])=true.
Proof. reflexivity. Qed.

Lemma hidden_stored_goal loc s c : In(Storage c)(h s) ->
 vc_valid no_pred hidden_nl(HVC loc s(cell_goal no_pred c)).
Proof. intros Member rho w Model; exact(@snapshot_resource_holds no_pred hidden_nl rho s w(Storage c)Model(or_introl Member)). Qed.
Lemma hidden_owns_first rho s w v : snapshot_models no_pred hidden_nl rho s w ->
 In(Storage(Cell(Lit 1)0(Some v)))(h s) ->wperm w 1.
Proof.
 intros Model Member.
 pose proof(@snapshot_resource_holds no_pred hidden_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as R.
 exact(proj1(@storage_holds_cell no_pred rho w(Cell(Lit 1)0(Some v))R)).
Qed.
Lemma hidden_write_goal loc s v : In(Storage(Cell(Lit 1)0(Some v)))(h s) ->
 vc_valid no_pred hidden_nl(HVC loc s(cell_goal no_pred(Cell(Lit 1)0 None))).
Proof.
 intros Member rho w Model.
 destruct(@snapshot_resource_holds no_pred hidden_nl rho s w(Storage(Cell(Lit 1)0(Some v)))Model(or_introl Member))as[p[Sub Meaning]].
 exists p; split; [exact Sub|]. eapply initialized_implies_permission; exact Meaning.
Qed.
Lemma hidden_log_valid : log_valid no_pred hidden_nl hidden_log.
Proof.
 repeat (constructor; [first[
   solve[intros rho w Model; exists(fun _=>False); split; intros a F; contradiction]
  |solve[intros rho w Model; exists(fun _=>False); split; [intros a F; contradiction|]; split;
    [eapply hidden_owns_first; [exact Model|cbn; auto]|intros a F; contradiction]]
  |solve[eapply hidden_write_goal; cbn; auto]
  |solve[apply hidden_stored_goal with(c:=choice_cell); cbn; auto]
  |solve[intros rho w Model pc po Sub Inv Heap a Hc Ho; exact(Inv a Hc)]
 ]|]).
 constructor.
Qed.

Definition hidden_final := written_world(written_world frame_world 2 0 0)1 0 0.
Lemma hidden_initial_model rho : models no_pred hidden_nl rho external_state frame_world.
Proof. destruct(external_initial_model rho)as[Heap[Opt[Env[Path NL]]]]; repeat split; try assumption; constructor. Qed.
Lemma hidden_finite : functions_preserve_finiteness hidden_impl.
Proof.
 intros fn args before result after Fin[Result[Same|Write]].
 - subst after; exact Fin.
 - eapply write_preserves_finiteness; eauto.
Qed.
Lemma hidden_actual_body rho : program_runs hidden_impl rho frame_world hidden_program hidden_final.
Proof.
 eapply PR_call with(values:=[])(address:=1)(result:=0)(middle:=written_world frame_world 2 0 0).
 - constructor.
 - reflexivity.
 - split; [reflexivity|right]. econstructor; [right; reflexivity|discriminate|reflexivity].
 - econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Lemma hidden_actual_loop rho : mixed_tree_runs hidden_impl rho frame_world
 (MWhile 9(HPhi QEmp)loop_guard(MProgram hidden_program))hidden_final.
Proof.
 eapply MR_while_true with(v:=7)(middle:=hidden_final).
 - constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
 - discriminate.
 - constructor; apply hidden_actual_body.
 - constructor; constructor; econstructor; [reflexivity|left; reflexivity|discriminate|reflexivity].
Qed.
Lemma hidden_actual_post_false : ~holds_in(data_at 2 0 9)hidden_final.
Proof. intros[p[Sub[N[Value Rest]]]]; discriminate Value. Qed.
Theorem hidden_no_post rho n : ~program_post no_pred hidden_nl rho n hidden_final hidden_tail.
Proof.
 intros[rho'[next[out[ll[lf[A[Le[Model[Wf[Bound[Run[Vl Vf]]]]]]]]]]]].
 destruct(@consume_mixed_sound no_pred hidden_nl rho'(fun _ _=>false)ground_checker(fun _=>false)
   20 out hidden_final(HPhi(QAtom(QData(QFree(Lit 2))0(Some(QFree(Lit 9)))))) PlanAtom ll pass_arm lf
   ground_checker_sound ltac:(intros id args E; discriminate) Model Wf pass_arm_preserves Run Vf)
   as[pc[residual[local_log[after_log[Sub[Meaning Rest]]]]]].
 apply hidden_actual_post_false; exists pc; split; assumption.
Qed.
Theorem hidden_loop_counterexample :
 hidden_attempt=(true,hidden_log) /\ log_valid no_pred hidden_nl hidden_log /\
 mixed_tree_runs hidden_impl(fun _=>0)frame_world
  (MWhile 9(HPhi QEmp)loop_guard(MProgram hidden_program))hidden_final /\
 ~program_post no_pred hidden_nl(fun _=>0)0 hidden_final hidden_tail.
Proof. repeat split; auto using hidden_symbolic_accepts,hidden_log_valid,hidden_actual_loop,hidden_no_post. Qed.

Definition hidden_repaired_attempt := mixed_guarded_exec_loop no_pred hidden_nl(fun _ _=>false)ground_checker
 external_keep(fun _=>false)external_keep hidden_selected external_plan 9 hidden_runner
 external_state(HPhi QEmp)loop_guard 0[]hidden_tail.
Definition hidden_repaired_log := Eval cbv in snd hidden_repaired_attempt.
Example hidden_repaired_still_checks_source : hidden_repaired_attempt=(true,hidden_repaired_log).
Proof. reflexivity. Qed.
Theorem hidden_repaired_rejects_stale_exit : ~log_valid no_pred hidden_nl hidden_repaired_log.
Proof.
 intro Valid; inversion Valid as[|vc rest First Tail]; subst.
 lazymatch type of First with vc_valid _ _ ?V=>
 assert(snapshot_models no_pred hidden_nl(fun _=>0)(antecedent V)hidden_final)as Model end.
 { split.
   - exists one; split; [intros a Own; left; exact Own|].
     exists one,(fun _=>False); split; [intros a H F; contradiction|].
     split; [intro a; cbn; tauto|]. split.
     + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
     + intros a F; contradiction.
   - split; [constructor|]. split; [constructor; [reflexivity|constructor]|].
     split; repeat constructor; cbn; discriminate. }
 specialize(First(fun _=>0)hidden_final Model).
 destruct First as[p[Sub[N[Value Foot]]]]; discriminate Value.
Qed.

Lemma hidden_initial_well_formed : heap_wf(freeze external_state) /\ bounded_state 0 external_state.
Proof. split; [split; [constructor|discriminate]|intros x H; contradiction]. Qed.
Lemma hidden_initial_finite : finite_world frame_world.
Proof.
 exists 3; intros a Big; split.
 - unfold frame_world,two_memory; cbn; destruct(Nat.eq_dec a 1), (Nat.eq_dec a 2); try reflexivity; lia.
 - intros[Own|Own]; unfold one,two in Own; lia.
Qed.
Example hidden_havoc_matches_source_writes :
 hidden_selected=select_havoc ground_checker external_state(effect_hints hidden_program).
Proof. reflexivity. Qed.
Lemma hidden_plan_scoped : selector_scoped external_plan.
Proof. intros s args n Bs Ba x H; contradiction. Qed.
