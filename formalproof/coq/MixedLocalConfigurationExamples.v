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
From HybridQCP Require Import MixedGuardedExamples MixedLocalConfiguration MixedSourceIndex GroundChecker.
Import ListNotations.

Definition hidden_address_policy : call_address_policy := fun _ _ address=>ground_checker[](sprop_eq address(Lit 1)).
Lemma hidden_address_policy_sound : call_address_policy_sound no_pred hidden_nl hidden_specs hidden_address_policy.
Proof.
 intros fn args address Checked rho values before consumed kind ActualArgs Sub[Kind Rest]Own; subst kind.
 exact(@ground_checker_sound[](sprop_eq address(Lit 1))Checked rho ltac:(constructor)).
Qed.
Definition computed_hidden_config := checked_local_configuration ground_checker hidden_address_policy(fun _=>[3])
 (fun _ _ _=>false)external_plan(fun _=>MProgram hidden_program).
Lemma computed_hidden_index : local_configuration_indexed(fun _=>MProgram hidden_program)repaired_hidden_tree.
Proof. split; [reflexivity|exact I]. Qed.
Lemma computed_hidden_resources : guarded_origin_resources no_pred hidden_nl hidden_specs hidden_impl
 ground_checker computed_hidden_config repaired_hidden_tree.
Proof. eapply checked_local_configuration_resources; auto using hidden_address_policy_sound,hidden_plan_scoped,computed_hidden_index. Qed.
Example computed_projection_keeps_variable_not_external :
 loop_keep_body(computed_hidden_config 9 external_state)private_cell=true /\
 loop_keep_body(computed_hidden_config 9 external_state)(Storage choice_cell)=false.
Proof. split; reflexivity. Qed.
Definition computed_hidden_attempt := exec_guarded_tree no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 computed_hidden_config
 external_state repaired_hidden_tree 0[](fun _=>pass_arm).
Example computed_hidden_run : computed_hidden_attempt=(true,skipn 2 hidden_log).
Proof. reflexivity. Qed.
Definition computed_hidden_verify_attempt := guarded_verify_function_raw no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 computed_hidden_config
 external_state repaired_hidden_function 0[].
Example computed_hidden_verify_run : computed_hidden_verify_attempt=(true,repaired_hidden_verify_log).
Proof. reflexivity. Qed.
Local Opaque guarded_verify_function_raw repaired_hidden_verify_log.
Theorem computed_hidden_function_sound : mixed_source_function_correct no_pred hidden_nl hidden_impl
 (fun _=>0)frame_world repaired_hidden_function.
Proof.
 pose proof(hidden_initial_model(fun _=>0))as Model; destruct(proj1 Model)as[p[Sub Heap]].
 eapply(@guarded_verify_function_raw_sound no_pred hidden_nl hidden_specs hidden_impl(fun _=>0)(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater 0 computed_hidden_config
 external_state repaired_hidden_function 0[]repaired_hidden_verify_log frame_world p(fun _=>False)).
 - exact repaired_hidden_interfaces.
 - exact computed_hidden_resources.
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
 - exact computed_hidden_verify_run.
 - exact repaired_hidden_verify_valid.
Qed.

Definition pointing_local_state := State(Snapshot true[]
 [Storage(Cell(Lit 1)0(Some(Lit 2)));Storage choice_cell][][(3,Lit 1)][]) [].
Example computed_projection_does_not_keep_the_pointee :
 loop_keep_body(computed_hidden_config 9 pointing_local_state)(Storage(Cell(Lit 1)0(Some(Lit 2))))=true /\
 loop_keep_body(computed_hidden_config 9 pointing_local_state)(Storage choice_cell)=false.
Proof. split; reflexivity. Qed.
Definition computed_hidden_bad_attempt := exec_guarded_tree no_pred hidden_nl(fun _ _=>false)ground_checker
 empty_write_updater empty_call_updater empty_declaration_updater empty_leave_updater hidden_specs 0 computed_hidden_config
 external_state repaired_hidden_tree 0[]hidden_tail.
Theorem computed_configuration_rejects_stale_external_value :
 ~log_valid no_pred hidden_nl(snd computed_hidden_bad_attempt).
Proof. exact hidden_repaired_rejects_stale_exit. Qed.

(* Both branches and nested bodies participate in the generated index. *)
Example hidden_source_index_checks : source_locationsb repaired_hidden_tree=true.
Proof. reflexivity. Qed.
Example hidden_duplicate_locations_rejected :
 source_locationsb(MSequence repaired_hidden_tree repaired_hidden_tree)=false.
Proof. reflexivity. Qed.
Example hidden_computed_body_lookup :
 source_body_index repaired_hidden_tree repaired_hidden_tree 9=MProgram hidden_program.
Proof. reflexivity. Qed.
Lemma hidden_source_index_resources :
 guarded_origin_resources no_pred hidden_nl hidden_specs hidden_impl ground_checker
 (checked_local_configuration ground_checker hidden_address_policy(fun _=>[3])
  (fun _ _ _=>false)external_plan(source_body_index repaired_hidden_tree repaired_hidden_tree))repaired_hidden_tree.
Proof.
 apply computed_source_configuration_resources; auto using hidden_address_policy_sound,hidden_plan_scoped.
 exact I.
Qed.
