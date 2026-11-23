From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume QuantifiedAssertions QuantifiedSupport ResourceProduction ProductionBinders
  MemoryFrame WriteCPS WriteBounds AssignmentCPS ReturnCall CallBounds CallArguments TemplateCall SourceCall ProgramExec
  HybridContracts HybridCallBoundary HybridInstantiation HybridTemplateCall HybridSourceCall HybridProgram
  SourceExamples CallBoundaryExamples SourceCallExamples HybridContractsExamples HybridTemplateExamples HybridProgramExamples
  MixedAssertions MixedMatching MixedContractKinds MixedCallBoundary MixedTemplateCall MixedSourceCall MixedProgram.
Import ListNotations.

(* Genuine full HFORMULA contracts: NL below separation and below an
   existential binder. The latter shares the returned value with the cell. *)
Definition nested_bit_pre := HSep (HNL 0 [QBound 0] QEmp) (HPhi QEmp).
Definition nested_bit_post := HExists (HNL 1 [QBound 1;QBound 2]
  (QSep (QAtom(QData(QBound 2) 0 (Some(QBound 0))))
        (QAtom(QRelation successor [QBound 0;QBound 1])))).
Definition choose_pair : plan_selector := fun _ _ _ => PlanSep PlanAtom PlanAtom.
Lemma choose_pair_scoped : selector_scoped choose_pair.
Proof. intros s args n Bs Ba z H; contradiction. Qed.
Definition mixed_bit_specs : mixed_specification_table := fun _ => MixedFunctionSpec
  nested_bit_pre nested_bit_post choose_pair keep_nothing no_private.

Lemma mixed_bit_contract fn : mixed_declared_contract no_pred parameter_nl hybrid_bit_impl fn no_private nested_bit_pre nested_bit_post.
Proof.
  intros rho values w pc kind Sub Pre.
  destruct Pre as [ka [kb [Kind [pa [pb [D [J [[Ka Left] [Kb Right]]]]]]]]].
  subst ka kb; cbn in Kind; subst kind.
  destruct values as [|a rest]; cbn in Left; [contradiction|].
  destruct Left as [[Owned [Nonzero [old Value]]] Empty].
  split.
  - exists 0,(written_world w a 0 1); split; [reflexivity|]. exists a,rest; split; [reflexivity|]. split; [left; reflexivity|].
    econstructor; eauto.
  - intros v middle [Fn [a' [rest' [Args [Bit Write]]]]]; inversion Args; subst a' rest'.
    inversion Write; subst middle; exists (fun b=>b=a); split.
    + constructor; [intros b F; contradiction|intros b F; contradiction|reflexivity].
    + split.
      * exists (S v); split.
        -- split; [exact Owned|]. cbn; unfold write; destruct (Nat.eq_dec a a); congruence.
        -- exists (fun b=>b=a),(fun _=>False); split; [intros b Hb F; contradiction|].
           split; [intro b; cbn; tauto|]. split.
           ++ split; [exact Nonzero|]. split.
              ** cbn; unfold write; destruct (Nat.eq_dec a a); congruence.
              ** intro b; reflexivity.
           ++ split; [reflexivity|intros b F; contradiction].
      * split; [intros b ->; exact Owned|intros b Own F; contradiction].
Qed.
Lemma mixed_bit_interfaces : mixed_interfaces no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater mixed_bit_specs hybrid_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact mixed_bit_contract.
  - intro fn; exact choose_pair_scoped.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
Qed.
Definition nested_pre_instance := HSep (HNL 0 [QFree(Lit 1)] QEmp) (HPhi QEmp).
Definition nested_pre_choice := MCSequence (MCNL (NLAtom 0 [Lit 1]) (FSpine CEmp)) (MCFormal (FSpine CEmp)).
Definition nested_source_vc := HVC 10 (freeze hybrid_caller_state) (mixed_goal no_pred parameter_nl nested_pre_instance).
Definition nested_choice_vc := HVC 10 (freeze hybrid_caller_state) (mixed_plan_goal no_pred parameter_nl nested_pre_choice).
Definition mixed_bit_log := firstn 7 hybrid_bit_log ++ [nested_choice_vc;nested_source_vc].
Example nested_contract_program_executes_both_symbolic_branches :
  exec_mixed_program no_pred parameter_nl (fun _ _=>false) no_solver empty_write_updater empty_call_updater mixed_bit_specs 0 hybrid_caller_state
    hybrid_bit_program 0 [] (fun _=>pass_arm) = (true,mixed_bit_log).
Proof. reflexivity. Qed.

Lemma nested_pre_holds rho w : models no_pred parameter_nl rho hybrid_caller_state w ->
  mixed_meaning no_pred parameter_nl rho [] w nested_pre_instance (fun _=>False).
Proof.
  intro Model.
  pose proof (@snapshot_resource_holds no_pred parameter_nl rho (freeze hybrid_caller_state) w private_cell Model
    ltac:(left; left; reflexivity)) as H.
  pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 1) 0 (Some(Lit 7))) H) as [Own [Nonzero Value]].
  exists (fun _=>False),(fun _=>False); split; [intros a F; contradiction|].
  split; [intro a; tauto|]. split; [|intros a F; contradiction].
  split; [split; [exact Own|]; split; [exact Nonzero|exists 7; exact Value]|intros a F; contradiction].
Qed.
Lemma nested_pre_checks_valid : log_valid no_pred parameter_nl [nested_choice_vc;nested_source_vc].
Proof.
  repeat constructor; intros rho w Model; exists (fun _=>False); split;
    try (intros a F; contradiction); apply nested_pre_holds,Model.
Qed.
Lemma mixed_bit_log_valid : log_valid no_pred parameter_nl mixed_bit_log.
Proof.
  apply Forall_app; split; [|exact nested_pre_checks_valid].
  apply Forall_forall; intros v Hin; pose proof hybrid_bit_log_valid as Valid; apply Forall_forall with (x:=v) in Valid; [exact Valid|].
  rewrite <- (firstn_skipn 7 hybrid_bit_log); apply in_or_app; left; exact Hin.
Qed.
Theorem mixed_bit_program_sound : program_result no_pred parameter_nl hybrid_bit_impl (fun _=>0)
  caller_world 0 hybrid_bit_program (fun _=>pass_arm).
Proof.
  eapply (@exec_mixed_program_sound hybrid_bit_program no_pred parameter_nl hybrid_bit_impl (fun _ _=>false) no_solver
    empty_write_updater empty_call_updater mixed_bit_specs 0 hybrid_caller_state caller_world (fun _=>0) 0 []
    (fun _=>pass_arm) mixed_bit_log).
  - exact mixed_bit_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - exact nested_contract_program_executes_both_symbolic_branches.
  - exact mixed_bit_log_valid.
Qed.
Theorem nested_contract_covers_both_actual_results :
  program_post no_pred parameter_nl (fun _=>0) 0 hybrid_bit_zero_final (fun _=>pass_arm) /\
  program_post no_pred parameter_nl (fun _=>0) 0 hybrid_bit_one_final (fun _=>pass_arm).
Proof. split; apply (proj2 mixed_bit_program_sound); auto using hybrid_bit_zero_trace,hybrid_bit_one_trace. Qed.

Definition mixed_bad_log := firstn 7 hybrid_bit_bad_log ++ [nested_choice_vc;nested_source_vc].
Example unsafe_branch_still_generates_its_vcs :
  exec_mixed_program no_pred parameter_nl (fun _ _=>false) no_solver empty_write_updater empty_call_updater mixed_bit_specs 0 hybrid_caller_state
    hybrid_bit_bad_program 0 [] (fun _=>pass_arm) = (true,mixed_bad_log).
Proof. reflexivity. Qed.
Theorem nested_contract_does_not_hide_the_unsafe_result : ~log_valid no_pred parameter_nl mixed_bad_log.
Proof.
  intro Valid; apply Forall_forall with (x:=hybrid_bit_bad_vc) in Valid; [|cbn; auto].
  destruct (Valid bad_valuation hybrid_bit_one_world reachable_true_branch_model) as [pc [Sub [Nonzero Rest]]].
  apply Nonzero; reflexivity.
Qed.
Definition mixed_invalid_argument_result := exec_mixed_program no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater mixed_bit_specs 0 hybrid_caller_state invalid_argument_program 0 [] (fun _=>pass_arm).
Example mixed_invalid_argument_preserves_the_read_check : In invalid_argument_vc (snd mixed_invalid_argument_result).
Proof. vm_compute; repeat (first [left; reflexivity|right]). Qed.
Theorem mixed_invalid_argument_rejected : ~log_valid no_pred parameter_nl (snd mixed_invalid_argument_result).
Proof.
  intro Valid; apply Forall_forall with (x:=invalid_argument_vc) in Valid; [|exact mixed_invalid_argument_preserves_the_read_check].
  destruct (Valid (fun _=>0) caller_world hybrid_caller_model) as [Own [Nonzero Rest]]; apply Nonzero; reflexivity.
Qed.
