From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS
  PredicateConsume PredicatePrecision ResourceProduction ConsumeSplit ConditionalConsume
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders
  MixedAssertions MixedMatching MixedConsumeCPS MixedReadExpansion MixedArgumentExpansion
  BoundReadExpressions ReadArguments SourceArgumentCompilation SharedResourceCompilation SharedResourceConsume
  SourceExamples MixedProductionExamples MixedReadExamples MixedArgumentExamples SharedResourceExamples.
Import ListNotations.
Set Implicit Arguments.
Definition shared_consume_state := State(Snapshot true[NLAtom 0[Lit 7;Lit 7]]explicit_seven[][][]) [].
Definition shared_consume_plan := PlanSep(PlanSep PlanAtom PlanAtom)(PlanLeft PlanAtom).
Definition shared_consume_chosen := MCSequence
  (MCFormal(FSequence(FSpine(CResource(Storage(Cell(Lit 1)0(Some(Lit 7))))))
    (FSpine(CPure(sprop_relation nonzero_list[])))))
  (MCNL(NLAtom 0[Lit 7;Lit 7])(FSpine(CPure(sprop_relation nonzero_list[])))).
Example shared_consume_matching : normalize_mixed[]shared_seven shared_consume_plan=Some shared_consume_chosen.
Proof. reflexivity. Qed.
Definition shared_consume_attempt := consume_resource_arguments no_pred same_sevens(fun _ _=>false)no_solver(fun _=>false)93
  mixed_base explicit_seven [] two_reads 0 0 shared_consume_state shared_consume_plan[]
  (fun out log=>(Nat.eqb(length(h(freeze out)))0,log)).
Definition shared_consume_log := Eval cbv in snd shared_consume_attempt.
Example shared_consume_actual_run : shared_consume_attempt=(true,shared_consume_log).
Proof. reflexivity. Qed.
Lemma shared_consume_evidence rho w : snapshot_models no_pred same_sevens rho(freeze shared_consume_state)w ->
  exists pc,subperm pc(wperm w) /\mixed_control_meaning no_pred same_sevens rho w shared_consume_chosen pc.
Proof.
  intro Model.
  destruct(@snapshot_resource_holds no_pred same_sevens rho(freeze shared_consume_state)w
    (Storage(Cell(Lit 1)0(Some(Lit 7))))Model(or_introl(or_introl eq_refl)))as[pc[Sub Cell]].
  exists pc; split; [exact Sub|].
  exists pc,(fun _=>False); split; [intros x H F; contradiction|]. split; [intro x; tauto|]. split.
  - exists pc,(fun _=>False); split; [intros x H F; contradiction|]. split; [intro x; tauto|].
    split; [exact Cell|]. split; [constructor|intros x F; contradiction].
  - split; [reflexivity|]. split; [constructor|intros x F; contradiction].
Qed.
Lemma shared_consume_log_valid : log_valid no_pred same_sevens shared_consume_log.
Proof.
  constructor; [intros rho w Model; constructor|].
  constructor; [intros rho w Model; constructor|].
  constructor.
  - intros rho w Model; exact(@snapshot_resource_holds no_pred same_sevens rho(freeze shared_consume_state)w
      (Storage(Cell(Lit 1)0(Some(Lit 7))))Model(or_introl(or_introl eq_refl))).
  - constructor.
    + intros rho w Model; exact(shared_consume_evidence Model).
    + constructor; [|constructor].
      intros rho w Model; destruct(shared_consume_evidence Model)as[pc[Sub Target]].
      exists pc; split; [exact Sub|].
      exact(@normalize_mixed_sound shared_seven no_pred same_sevens rho[]shared_consume_plan shared_consume_chosen w pc
        shared_consume_matching Target).
Qed.

Lemma shared_consume_state_models rho : models no_pred same_sevens rho shared_consume_state w_entry.
Proof.
  destruct(explicit_seven_frame rho)as[po[pe[Old[Extra[Disj[Subo Sube]]]]]].
  split; [exists pe; auto|]. split; [constructor|]. split; [constructor|].
  split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Example shared_consume_five_checks : length shared_consume_log=5.
Proof. reflexivity. Qed.
Theorem shared_consume_restores_source_and_transfers rho : exists pc out ll lf,
  production_frame no_pred rho mixed_base w_entry explicit_seven /\
  source_argument_nl same_sevens rho [] w_entry two_reads 0 /\
  subperm pc(wperm w_entry) /\mixed_meaning no_pred same_sevens rho [] w_entry shared_seven pc /\
  symbolic_models no_pred rho(freeze out)(transfer w_entry pc) /\heap_wf(freeze out) /\
  ~wperm(transfer w_entry pc)1 /\
  (Nat.eqb(length(h(freeze out)))0,ll)=(true,lf) /\
  log_valid no_pred same_sevens ll /\log_valid no_pred same_sevens lf.
Proof.
  destruct(@consume_source_resource_arguments_sound no_pred same_sevens rho(fun _ _=>false)no_solver(fun _=>false)93
    mixed_base explicit_seven [] two_reads 0 0 shared_consume_state w_entry(fun _=>False)shared_consume_plan[]
    (fun out log=>(Nat.eqb(length(h(freeze out)))0,log))shared_consume_log
    no_solver_sound(conservative_policy_sound no_pred)(shared_consume_state_models rho)
    ltac:(split; [constructor|discriminate])(mixed_base_model no_pred same_sevens rho w_entry)
    ltac:(intros x H; contradiction)ltac:(intros x H; contradiction)ltac:(intros x H; contradiction)
    ltac:(intros x H; contradiction)ltac:(repeat constructor)
    ltac:(intros x F; contradiction)ltac:(intros x F; contradiction)
    ltac:(intros pc Sub Meaning x H F; contradiction)
    ltac:(intros out log vc H; exact H)shared_consume_actual_run shared_consume_log_valid)
    as[pc[out[ll[lf[Frame[Source[Sub[Meaning[After[Wf[Removed Rest]]]]]]]]]]].
  exists pc,out,ll,lf; split; [exact Frame|]. split; [exact Source|]. split; [exact Sub|].
  split; [exact Meaning|]. split; [exact After|]. split; [exact Wf|]. split; [|exact Rest].
  exact(Removed(Lit 1)0(Some(Lit 7))(or_introl eq_refl)).
Qed.
