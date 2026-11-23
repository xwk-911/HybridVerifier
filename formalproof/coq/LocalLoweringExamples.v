From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume Consolidate
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ResourceProduction
  Expand ExpandProduce ElaborationClosure ElaborationInterface ControlExpansion ControlElaboration LocalLowering
  CallArguments SourceExamples ExpandExamples ElaborationExamples.
Import ListNotations.

Definition uninit_context := State(Snapshot false [] [Storage(Cell(Lit 1)0 None)] [] [(0,Lit 1)] [])[].
Definition uninit_world := World(fun a=>if Nat.eq_dec a 1 then Some(0,None) else None)(fun a=>a=1)
  (fun x=>if Nat.eq_dec x 0 then Some 1 else None).
Definition skipped_local := short_or(CAtom(EValue(Lit 1)))(CAtom(ELocal 0 0)).
Definition selected_local := short_or(CAtom(EValue(Lit 0)))(CAtom(ELocal 0 0)).
Definition local_paths := lower_expand no_solver uninit_context skipped_local 0.
Definition skipped_path := PathExpansion(Expansion(Lit 1)0[])[Unary truth_value(Lit 1)].
Example address_lowering_does_not_read_the_local : lower_cexpr [(0,Lit 1)] skipped_local=
  Some(short_or(CAtom(EValue(Lit 1)))(CAtom(ERead(EValue(Lit 1))0))).
Proof. reflexivity. Qed.
Example skipped_path_is_present_without_resources : In skipped_path local_paths /\ expanded_delta(path_out skipped_path)=[].
Proof. split; [left; reflexivity|reflexivity]. Qed.
Lemma local_paths_scoped : Forall(fun p=>expansion_scoped 0(assertion_path p))local_paths.
Proof. apply lower_expand_scoped; intros x H; contradiction. Qed.
Lemma skipped_formula_true rho m : formula_meaning no_pred rho [] (closed_control 0 local_paths)m(fun _=>False).
Proof.
  apply(@closed_control_meaning no_pred rho 0 local_paths m _ local_paths_scoped).
  exists skipped_path; split; [exact(proj1 skipped_path_is_present_without_resources)|].
  exists rho; split; [intros x H; reflexivity|]. split; [intros a H; contradiction|].
  split; [constructor; [discriminate|constructor]|discriminate].
Qed.
Lemma uninit_heap : heap_meaning no_pred zero_rho(h(freeze uninit_context))(wmem uninit_world)(fun a=>a=1).
Proof.
  exists(fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
  split; [intro a; tauto|]. split.
  - split; [discriminate|]. split; [exists None; reflexivity|intro a; reflexivity].
  - intros a F; contradiction.
Qed.
Lemma uninit_model : models no_pred read_nl zero_rho uninit_context uninit_world.
Proof.
  split; [exists(fun a=>a=1); split; [intros a H; exact H|exact uninit_heap]|].
  split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Theorem skipped_uninitialized_local_is_safe : exists v, cevaluates zero_rho uninit_world skipped_local v /\ v<>0.
Proof.
  eapply(@lower_expand_evaluates no_pred read_nl zero_rho no_solver uninit_context uninit_world skipped_local 0
    (fun a=>a=1)(fun _=>False)).
  - exact no_solver_sound.
  - exact uninit_model.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact uninit_heap.
  - intros a H; exact H.
  - apply skipped_formula_true.
  - intros a F; contradiction.
  - intros a F; contradiction.
Qed.
Example eager_parameter_read_fails :
  eval_arguments no_solver uninit_context [CAtom(ELocal 0 0)]0[](fun _ _ _ log=>(true,log))=(false,[]).
Proof. reflexivity. Qed.
Theorem uninitialized_local_cannot_evaluate rho v : ~cevaluates rho uninit_world(CAtom(ELocal 0 0))v.
Proof.
  intro E; inversion E; subst.
  match goal with H:evaluates _ _ (ELocal 0 0) _ |- _ => inversion H; subst end.
  match goal with H:wenv uninit_world 0=Some ?p |- _ => change(Some 1=Some p) in H; inversion H; subst end.
  discriminate.
Qed.
Theorem selected_uninitialized_local_is_unsafe rho v : ~cevaluates rho uninit_world selected_local v.
Proof.
  intro E; inversion E; subst.
  - match goal with H:cevaluates _ _ (CAtom(EValue(Lit 0))) _ |- _ => inversion H; subst end.
    match goal with H:evaluates _ _ (EValue(Lit 0)) _ |- _ => inversion H; subst end; contradiction.
  - match goal with H:cevaluates _ _ (CUnary _ (CAtom(ELocal 0 0))) _ |- _ => inversion H; subst end.
    eapply uninitialized_local_cannot_evaluate; eauto.
Qed.

Definition skipped_pure := sprop_relation nonzero_values[tests_value(path_tests skipped_path)(Lit 1)].
Definition skipped_plan := PlanLeft PlanAtom.
Definition skipped_log := [HVC 0(freeze(consolidate uninit_context))(fun rho _=>prop_meaning skipped_pure rho);
  HVC 0(freeze uninit_context)(control_goal no_pred(FSpine(CPure skipped_pure)));
  HVC 0(freeze uninit_context)(assertion_goal no_pred(closed_control 0 local_paths))].
Example actual_skipped_local_consumption : consume_control no_pred(fun _ _=>false)no_solver uninit_context
  0 local_paths skipped_plan [] pass_arm=(true,skipped_log).
Proof. reflexivity. Qed.
Lemma skipped_log_valid : log_valid no_pred read_nl skipped_log.
Proof.
  constructor; [intros rho w M; discriminate|]. constructor.
  - intros rho w M; exists(fun _=>False); split; [intros a F; contradiction|].
    split; [discriminate|intros a F; contradiction].
  - constructor; [|constructor]. intros rho w M; exists(fun _=>False); split;
      [intros a F; contradiction|apply skipped_formula_true].
Qed.
Theorem actual_skipped_consumption_sound : exists pc out ll lf,
  subperm pc(wperm uninit_world) /\ control_meaning no_pred zero_rho 0 local_paths(wmem uninit_world)pc /\
  symbolic_models no_pred zero_rho(freeze out)(transfer uninit_world pc) /\ heap_wf(freeze out) /\
  pass_arm out ll=(true,lf) /\ log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  eapply(@consume_control_sound no_pred read_nl zero_rho(fun _ _=>false)no_solver uninit_context uninit_world
    0 local_paths skipped_plan [] pass_arm skipped_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - exact uninit_model.
  - split; [constructor|reflexivity].
  - exact local_paths_scoped.
  - intros st log v H; exact H.
  - exact actual_skipped_local_consumption.
  - exact skipped_log_valid.
Qed.
Example actual_skipped_production : produce_control no_solver uninit_context 0 local_paths 0 [](fun _=>pass_arm)=(true,[]).
Proof. reflexivity. Qed.

(* An initialized local pointer is an ambient read dependency: reusing its
   existing store leaves only the pointed object in the expansion delta. *)
Definition reused_paths := lower_expand no_solver expand_entry(CAtom repeated_read)0.
Example existing_local_is_not_duplicated : reused_paths=[PathExpansion expected_expansion []] /\
  expanded_delta expected_expansion=[Storage(Cell(Lit 2)0(Some(Sym 0)))].
Proof. split; reflexivity. Qed.
Lemma reused_formula_true : formula_meaning no_pred zero_rho [] (closed_control 0 reused_paths)
  (wmem expand_world)(fun a=>a=2).
Proof.
  change (formula_meaning no_pred zero_rho [] compiled_shared (wmem expand_world)(fun a=>a=2) \/
    formula_meaning no_pred zero_rho [] false_formula (wmem expand_world)(fun a=>a=2)).
  left; apply(@closed_expansion_meaning no_pred zero_rho 0 expected_expansion _ _ (proj1 shared_scoped)(proj2 shared_scoped));
    exact expansion_has_sl_witness.
Qed.
Theorem reused_local_source_evaluates : exists v, cevaluates zero_rho expand_world(CAtom repeated_read)v /\ v<>0.
Proof.
  eapply(@lower_expand_evaluates no_pred read_nl zero_rho no_solver expand_entry expand_world(CAtom repeated_read)0
    (fun a=>a=1)(fun a=>a=2)).
  - exact no_solver_sound.
  - exact expand_entry_models.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact expand_old_heap.
  - intros a H; left; exact H.
  - exact reused_formula_true.
  - intros a H; right; exact H.
  - intros a A B; congruence.
Qed.

Theorem reused_local_production_sound : exists rho' next out pout ll lf,
  agrees_below 0 zero_rho rho' /\ 0<=next /\ bounded_state next out /\ models no_pred read_nl rho' out expand_world /\
  heap_wf(freeze out) /\ heap_meaning no_pred rho'(h(freeze out))(wmem expand_world)pout /\
  joins(fun a=>a=1)(fun a=>a=2)pout /\ pass_arm out ll=(true,lf) /\
  log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  assert(Forall(fun p=>expansion_scoped 0(assertion_path p))reused_paths)as Scope.
  { apply lower_expand_scoped; intros x H; contradiction. }
  eapply(@produce_control_sound no_pred read_nl zero_rho no_solver expand_entry expand_world 0 reused_paths 0
    (fun a=>a=1)(fun a=>a=2)[](fun _=>pass_arm)[]).
  - exact no_solver_sound.
  - exact expand_entry_models.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - lia.
  - exact Scope.
  - exact expand_old_heap.
  - intros a H; left; exact H.
  - apply(@closed_control_meaning no_pred zero_rho 0 reused_paths _ _ Scope); exact reused_formula_true.
  - intros a H; right; exact H.
  - intros a A B; congruence.
  - intros next st log v H; exact H.
  - reflexivity.
  - constructor.
Qed.
