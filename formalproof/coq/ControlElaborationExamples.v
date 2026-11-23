From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume Consolidate
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ResourceProduction
  Expand ExpandProduce ElaborationClosure ElaborationInterface ControlExpansion ControlElaboration
  SourceExamples ExpandExamples.
Import ListNotations.

Definition null_read := CRead(CAtom(EValue(Lit 0))) 0.
Definition guarded_read := CIf(CAtom shared_read)(CAtom repeated_read) null_read.
Definition guarded_paths := expand_control no_solver expand_entry guarded_read 0.
Definition live_path := PathExpansion expected_expansion [Unary truth_value(Sym 0)].
Definition dead_path := PathExpansion
  (Expansion(Sym 1) 2 [Storage(Cell(Lit 0) 0 (Some(Sym 1)));Storage(Cell(Lit 2) 0 (Some(Sym 0)))])
  [Unary (fun v=>if Nat.eqb v 0 then 1 else 0)(Sym 0)].
Example exact_guarded_paths : guarded_paths=[live_path;dead_path].
Proof. reflexivity. Qed.
Example selected_path_reuses_guard_read : expanded_delta(path_out live_path)=expanded_delta expected_expansion.
Proof. reflexivity. Qed.
Lemma guarded_scoped : Forall(fun p=>expansion_scoped 0(assertion_path p))guarded_paths.
Proof. apply control_expansion_scoped; intros x H; contradiction. Qed.
Lemma guarded_meaning : control_meaning no_pred zero_rho 0 guarded_paths(wmem expand_world)(fun a=>a=2).
Proof.
  exists live_path; split; [rewrite exact_guarded_paths; left; reflexivity|].
  exists(fun _=>9); split; [intros x H; lia|]. split.
  - exists(fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor; [discriminate|constructor]|discriminate].
Qed.
Lemma guarded_closed_meaning : formula_meaning no_pred zero_rho [] (closed_control 0 guarded_paths)
  (wmem expand_world)(fun a=>a=2).
Proof. apply (@closed_control_meaning no_pred zero_rho 0 guarded_paths _ _ guarded_scoped); exact guarded_meaning. Qed.
Theorem compiled_guarded_expression_evaluates : exists v, cevaluates zero_rho expand_world guarded_read v /\ v<>0.
Proof.
  eapply (@control_meaning_evaluates no_pred read_nl zero_rho no_solver expand_entry expand_world guarded_read 0
    (fun a=>a=1)(fun a=>a=2)).
  - exact no_solver_sound.
  - exact expand_entry_models.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact expand_old_heap.
  - intros a H; left; exact H.
  - exact guarded_meaning.
  - intros a H; right; exact H.
  - intros a A B; congruence.
Qed.
Theorem null_branch_unsatisfiable rho m pc :
  ~expanded_pure_meaning no_pred rho 0(assertion_path dead_path)m pc.
Proof. intros [r [A [[p [q [D [J [[NZ Rest] Tail]]]]] True]]]; apply NZ; reflexivity. Qed.

Definition skipped_null := short_or(CAtom(EValue(Lit 1)))null_read.
Definition skipped_paths := expand_control no_solver empty_expand_entry skipped_null 0.
Definition skip_path := PathExpansion(Expansion(Lit 1)0[])[Unary truth_value(Lit 1)].
Example skipped_path_has_no_resource : In skip_path skipped_paths /\ expanded_delta(path_out skip_path)=[].
Proof. split; [left; reflexivity|reflexivity]. Qed.
Lemma skipped_scoped : Forall(fun p=>expansion_scoped 0(assertion_path p))skipped_paths.
Proof. apply control_expansion_scoped; intros x H; contradiction. Qed.
Lemma skipped_meaning rho m : control_meaning no_pred rho 0 skipped_paths m(fun _=>False).
Proof.
  exists skip_path; split; [exact(proj1 skipped_path_has_no_resource)|].
  exists rho; split; [intros x H; reflexivity|]. split; [intros a H; contradiction|].
  split; [constructor; [discriminate|constructor]|discriminate].
Qed.
Theorem skipped_null_needs_no_permission rho m :
  formula_meaning no_pred rho [] (closed_control 0 skipped_paths) m(fun _=>False).
Proof. apply (@closed_control_meaning no_pred rho 0 skipped_paths m _ skipped_scoped); apply skipped_meaning. Qed.
Definition skip_prop := sprop_relation nonzero_values [tests_value(path_tests skip_path)(Lit 1)].
Definition skip_state := with_mode empty_expand_entry true.
Definition skip_plan := PlanLeft PlanAtom.
Definition skip_chosen := FSpine(CPure skip_prop).
Definition skip_log := [HVC 0(freeze(consolidate skip_state))(fun rho _=>prop_meaning skip_prop rho);
  HVC 0(freeze skip_state)(control_goal no_pred skip_chosen);
  HVC 0(freeze skip_state)(assertion_goal no_pred(closed_control 0 skipped_paths))].
Example actual_skipped_consume : consume_control no_pred(fun _ _=>false)no_solver skip_state 0 skipped_paths skip_plan [] pass_arm
  = (true,skip_log).
Proof. reflexivity. Qed.
Lemma skipped_log_valid : log_valid no_pred read_nl skip_log.
Proof.
  constructor; [intros rho w M; discriminate|]. constructor.
  - intros rho w M; exists(fun _=>False); split; [intros a F; contradiction|].
    split; [discriminate|intros a F; contradiction].
  - constructor; [|constructor]. intros rho w M; exists(fun _=>False); split;
      [intros a F; contradiction|apply skipped_null_needs_no_permission].
Qed.
Example actual_skipped_produce : produce_control no_solver empty_expand_entry 0 skipped_paths 0 [] (fun _=>pass_arm)=(true,[]).
Proof. reflexivity. Qed.
(* Satisfiability of the left path does not legitimise the right path. A plan
   choosing the null read cannot be validated even though it may return true. *)
Definition forced_null := short_or(CAtom(EValue(Lit 0)))null_read.
Lemma null_read_has_no_concrete_evaluation rho w v : ~cevaluates rho w null_read v.
Proof.
  intro E; inversion E; subst.
  match goal with H : cevaluates _ _ (CAtom(EValue(Lit 0))) ?p |- _ =>
    inversion H; subst; match goal with H : evaluates _ _ (EValue(Lit 0)) _ |- _ => inversion H; subst end end.
  contradiction.
Qed.
Theorem forced_null_is_not_safe rho w v : ~cevaluates rho w forced_null v.
Proof.
  intro E; inversion E; subst.
  - match goal with H : cevaluates _ _ (CAtom(EValue(Lit 0))) ?p |- _ =>
      inversion H; subst; match goal with H : evaluates _ _ (EValue(Lit 0)) _ |- _ => inversion H; subst end end.
    contradiction.
  - match goal with H : cevaluates _ _ (CUnary _ null_read) _ |- _ => inversion H; subst end.
    eapply null_read_has_no_concrete_evaluation; eauto.
Qed.

Definition empty_world := World(fun _=>None)(fun _=>False)(fun _=>None).
Lemma skip_state_models : models no_pred read_nl zero_rho skip_state empty_world.
Proof.
  split; [exists(fun _=>False); split; intros a F; contradiction|].
  split; [constructor|]. split; [constructor|]. split; constructor.
Qed.
Definition forced_paths := expand_control no_solver skip_state forced_null 0.
Lemma forced_scoped : Forall(fun p=>expansion_scoped 0(assertion_path p))forced_paths.
Proof. apply control_expansion_scoped; intros x H; contradiction. Qed.
Theorem forced_null_consume_cannot_validate plan final :
  consume_control no_pred(fun _ _=>false)no_solver skip_state 0 forced_paths plan [] pass_arm=(true,final) ->
  ~log_valid no_pred read_nl final.
Proof.
  intros Run Valid.
  destruct(@consume_control_sound no_pred read_nl zero_rho(fun _ _=>false)no_solver skip_state empty_world
    0 forced_paths plan [] pass_arm final no_solver_sound ltac:(intros id args E; discriminate)
    skip_state_models ltac:(split; [constructor|discriminate]) forced_scoped
    ltac:(intros s log v H; exact H) Run Valid) as [pc [out [ll [lf [Sub [Target Rest]]]]]].
  destruct(@control_meaning_evaluates no_pred read_nl zero_rho no_solver skip_state empty_world forced_null 0
    (fun _=>False) pc no_solver_sound skip_state_models ltac:(intros x H; contradiction)
    ltac:(intros x H; contradiction) ltac:(intros x H; contradiction) ltac:(intros x H; contradiction)
    Target Sub ltac:(intros a A F; contradiction)) as [v [Eval Nonzero]].
  exact(@forced_null_is_not_safe zero_rho empty_world v Eval).
Qed.
Definition forced_plan := PlanRight(PlanLeft(PlanWitness(QFree(Lit 0))(PlanSep PlanAtom PlanAtom))).
Definition forced_result := consume_control no_pred(fun _ _=>false)no_solver skip_state 0 forced_paths forced_plan [] pass_arm.
Example forced_null_returns_pending_success : fst forced_result=true.
Proof. reflexivity. Qed.
Theorem pending_success_is_rejected : ~log_valid no_pred read_nl(snd forced_result).
Proof.
  apply (@forced_null_consume_cannot_validate forced_plan(snd forced_result)).
  exact (surjective_pairing forced_result).
Qed.
