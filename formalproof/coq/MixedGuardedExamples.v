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
From HybridQCP Require Import MixedExternalLoop MixedGuardedTree MixedGuardedOrigin MixedGuardedComposition MixedSyntaxComposition MixedGuardedVerify MixedVerify MixedTreeSoundness MixedTreeAnalysis MixedTreeFootprints MixedEffectAnalysis HybridEffects ResourceFilter ScopeExitCPS StructuredProgram.
Import ListNotations.

Definition repaired_hidden_tree := MWhile 9(HPhi QEmp)loop_guard(MProgram hidden_program).
Definition repaired_hidden_config : loop_configuration := fun _ s=>
 LoopConfig external_keep(fun _=>false)(select_havoc ground_checker s(effect_hints hidden_program))external_plan.
Lemma repaired_hidden_interfaces : mixed_tree_interfaces no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs hidden_impl.
Proof.
 constructor; [exact hidden_interfaces|exact hidden_finite|apply empty_declaration_updater_sound|
 exact empty_declaration_updater_scoped|apply empty_leave_updater_sound|exact empty_leave_updater_scoped].
Qed.
Lemma hidden_private_call_protection rho env :
 mixed_tree_call_protection no_pred hidden_nl hidden_specs rho env 1(MProgram hidden_program).
Proof.
 intros fn es values before consumed kind Site Env Args Sub Pre Own.
 destruct Pre as[Kind Rest]; subst kind; reflexivity.
Qed.
Lemma hidden_analyzed_retained_heap hs rho env m p :
 Forall(fun r=>external_keep r=true)hs ->heap_meaning no_pred rho hs m p ->
 mixed_tree_analyzed_heap no_pred hidden_nl hidden_specs rho env(MProgram hidden_program)hs m p.
Proof.
 revert p; induction hs as[|r hs IH]; intros p Kept Heap; [exact Heap|].
 inversion Kept as[|? ? Kr Kh]; subst.
 destruct Heap as[pr[ph[D[J[R H]]]]]; exists pr,ph; split; [exact D|]. split; [exact J|]. split.
 - split; [exact R|]. destruct r as[[a T v]|id args]; [|discriminate].
   destruct a; try discriminate; apply Nat.eqb_eq in Kr; subst n.
   split; [|exact I]. intros a Own.
   assert(a=1)as Eq.
   { destruct v; cbn in R; destruct R as[N[V Foot]]; apply Foot,Own. }
   subst a; apply hidden_private_call_protection.
 - apply IH; assumption.
Qed.
Lemma repaired_hidden_resources : guarded_origin_resources no_pred hidden_nl hidden_specs hidden_impl
 ground_checker repaired_hidden_config repaired_hidden_tree.
Proof.
 split; [exact I|]. intros s w rho n Model Wf Bound Vars Fin; constructor.
 - exact hidden_plan_scoped.
 - reflexivity.
 - destruct Model as[[p[Sub Heap]]Rest].
   destruct(@filter_heap_subperm no_pred rho external_keep(h(freeze s))(wmem w)p Heap)as[q[Sq Hq]].
   exists q; split; [intros a H; apply Sub,Sq,H|].
   apply hidden_analyzed_retained_heap; [|exact Hq].
   apply Forall_forall; intros r Member; apply filter_In in Member; tauto.
Qed.
Definition repaired_hidden_safe_attempt := exec_guarded_tree no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 repaired_hidden_config
 external_state repaired_hidden_tree 0[](fun _=>pass_arm).
Example repaired_hidden_safe_run : repaired_hidden_safe_attempt=(true,skipn 2 hidden_log).
Proof. reflexivity. Qed.
Lemma repaired_hidden_safe_log : log_valid no_pred hidden_nl(skipn 2 hidden_log).
Proof.
 pose proof hidden_log_valid as Valid; rewrite <-(firstn_skipn 2 hidden_log)in Valid.
 apply Forall_app in Valid; tauto.
Qed.
Local Opaque exec_guarded_tree hidden_log.
Theorem repaired_hidden_tree_sound : mixed_tree_ready_result no_pred hidden_nl hidden_specs hidden_impl
 (fun _=>0)frame_world 0 repaired_hidden_tree(fun _=>pass_arm).
Proof.
 eapply(@exec_guarded_origin_composition repaired_hidden_tree no_pred hidden_nl hidden_impl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 repaired_hidden_config
 external_state frame_world(fun _=>0)0[](fun _=>pass_arm)(skipn 2 hidden_log)).
 - exact repaired_hidden_interfaces.
 - exact repaired_hidden_resources.
 - apply hidden_initial_model.
 - exact(proj1 hidden_initial_well_formed).
 - exact(proj2 hidden_initial_well_formed).
 - intros x H; contradiction.
 - exact hidden_initial_finite.
 - intro; exact pass_arm_preserves.
 - exact repaired_hidden_safe_run.
 - exact repaired_hidden_safe_log.
Qed.
Local Transparent exec_guarded_tree hidden_log.
Definition repaired_hidden_bad_attempt := exec_guarded_tree no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 repaired_hidden_config
 external_state repaired_hidden_tree 0[]hidden_tail.
Theorem repaired_hidden_tree_rejects_old_value : ~log_valid no_pred hidden_nl(snd repaired_hidden_bad_attempt).
Proof. exact hidden_repaired_rejects_stale_exit. Qed.

Definition repaired_hidden_function := MixedSourceFunction(HPhi QEmp)(HPhi QEmp)
 repaired_hidden_tree(fun _=>false)external_plan.
Definition repaired_hidden_verify_attempt := guarded_verify_function_raw no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 repaired_hidden_config
 external_state repaired_hidden_function 0[].
Definition repaired_hidden_verify_log := Eval cbv in snd repaired_hidden_verify_attempt.
Example repaired_hidden_verify_runs : repaired_hidden_verify_attempt=(true,repaired_hidden_verify_log).
Proof. reflexivity. Qed.
Lemma repaired_hidden_verify_valid : log_valid no_pred hidden_nl repaired_hidden_verify_log.
Proof.
 do 2(constructor; [intros rho w Model; exists(fun _=>False); split; intros a F; contradiction|]).
 exact repaired_hidden_safe_log.
Qed.
Local Opaque guarded_verify_function_raw repaired_hidden_verify_log.
Theorem repaired_hidden_function_sound : mixed_source_function_correct no_pred hidden_nl hidden_impl
 (fun _=>0)frame_world repaired_hidden_function.
Proof.
 pose proof(hidden_initial_model(fun _=>0))as Model.
 destruct(proj1 Model)as[p[Sub Heap]].
 eapply(@guarded_verify_function_raw_sound no_pred hidden_nl hidden_specs hidden_impl(fun _=>0)(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 repaired_hidden_config
 external_state repaired_hidden_function 0[]repaired_hidden_verify_log frame_world p(fun _=>False)).
 - exact repaired_hidden_interfaces.
 - exact repaired_hidden_resources.
 - exact Model.
 - exact(proj1 hidden_initial_well_formed).
 - exact(proj2 hidden_initial_well_formed).
 - intros x H; contradiction.
 - exact hidden_initial_finite.
 - exact Heap.
 - exact Sub.
 - intros a F; contradiction.
 - intros a F; contradiction.
 - intros a F; contradiction.
 - exact repaired_hidden_verify_runs.
 - exact repaired_hidden_verify_valid.
Qed.
