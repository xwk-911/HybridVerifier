From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume PredicatePrecision StorageConsume ConsumeSplit ConditionalConsume Consolidate
  QuantifiedAssertions QuantifiedSupport QuantifiedControl ProductionBinders ResourceProduction
  Expand ExpandProduce ElaborationClosure ElaborationInterface SourceExamples ExpandExamples.
Import ListNotations.
Definition compiled_shared := closed_expansion 0 expected_expansion.
Example shared_read_compiles_once : compiled_shared=
  QExists(QSep(QAtom(QData(QFree(Lit 2)) 0 (Some(QBound 0))))
    (QAtom(QRelation nonzero_values [QBinary eq_value (QBound 0)(QBound 0)]))).
Proof. reflexivity. Qed.
Lemma shared_scoped : expansion_scoped 0 expected_expansion.
Proof.
  eapply (@actual_expansion_scoped repeated_read no_solver expand_entry 0 expected_expansion);
    [intros x H; contradiction|intros x H; contradiction|exact reused_local_and_new_value].
Qed.
Definition shared_pure := sprop_relation nonzero_values [Binary eq_value (Sym 0)(Sym 0)].
Definition shared_cell := Storage(Cell(Lit 2) 0 (Some(Sym 0))).
Definition produced := assume (produce_chunk expand_entry shared_cell) shared_pure.
Example actual_shared_production (Q : nat -> continuation) log :
  produce_elaborated no_solver expand_entry 0 expected_expansion 0 log Q=Q 1 produced log.
Proof. reflexivity. Qed.
Definition consume_start := with_mode produced true.
Definition chosen_shared := FSequence(FSpine(CResource shared_cell))(FSpine(CPure shared_pure)).
Definition shared_plan := PlanWitness(QFree(Sym 0))(PlanSep PlanAtom PlanAtom).
Definition whole_vc := HVC 0 (freeze consume_start)(assertion_goal no_pred compiled_shared).
Definition chosen_vc := HVC 0 (freeze consume_start)(control_goal no_pred chosen_shared).
Definition cell_vc := HVC 0 (freeze(consolidate consume_start))(cell_goal no_pred(Cell(Lit 2) 0 (Some(Sym 0)))).
Definition pure_vc := HVC 0 (freeze(consolidate consume_start))(fun rho _=>prop_meaning shared_pure rho).
Definition shared_log := [pure_vc;cell_vc;chosen_vc;whole_vc].
Example actual_shared_consumption :
  consume_elaborated no_pred (fun _ _=>false) no_solver consume_start 0 expected_expansion shared_plan [] pass_arm=(true,shared_log).
Proof. reflexivity. Qed.
Lemma shared_pure_true rho : prop_meaning shared_pure rho.
Proof. change (eq_value(rho 0)(rho 0)<>0); unfold eq_value; rewrite Nat.eqb_refl; discriminate. Qed.
Lemma target_cell_from_snapshot rho w : models no_pred read_nl rho consume_start w ->
  holds_in (resource_meaning no_pred rho shared_cell) w.
Proof.
  intro Model; eapply snapshot_resource_holds; [exact Model|left; left; reflexivity].
Qed.
Lemma shared_log_valid : log_valid no_pred read_nl shared_log.
Proof.
  constructor; [intros rho w Model; apply shared_pure_true|]. constructor.
  - intros rho w Model; eapply snapshot_resource_holds; [exact Model|left; left; reflexivity].
  - constructor.
    + intros rho w Model; destruct (target_cell_from_snapshot rho w Model) as [p [Sub Cell]].
      exists p; split; [exact Sub|]. exists p,(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; cbn; tauto|]. split; [exact Cell|]. split; [apply shared_pure_true|intros a F; contradiction].
    + constructor; [|constructor]. intros rho w Model.
      destruct (target_cell_from_snapshot rho w Model) as [p [Sub Cell]].
      exists p; split; [exact Sub|]. exists (rho 0).
      exists p,(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; cbn; tauto|]. split; [exact Cell|]. split; [apply shared_pure_true|intros a F; contradiction].
Qed.
Lemma consume_start_model : models no_pred read_nl (fun _=>9) consume_start expand_world.
Proof.
  assert (models no_pred read_nl (fun _=>9) expand_entry expand_world) as Base.
  { apply (@snapshot_agree no_pred read_nl zero_rho (fun _=>9) (freeze expand_entry) expand_world);
      [intros x H; contradiction|exact expand_entry_models]. }
  apply assume_models; split; [|apply shared_pure_true].
  eapply produce_chunk_sound; [exact Base|].
  exists (fun a=>a=1),(fun a=>a=2); split.
  - exact expand_old_heap.
  - split; [split; [discriminate|split; [reflexivity|intro a; reflexivity]]|].
    split; [intros a A B; congruence|]. split; [intros a H; left; exact H|intros a H; right; exact H].
Qed.
Theorem consumption_has_the_original_expansion_meaning : exists pc out ll lf,
  subperm pc (wperm expand_world) /\ expanded_pure_meaning no_pred (fun _=>9) 0 expected_expansion (wmem expand_world) pc /\
  symbolic_models no_pred (fun _=>9) (freeze out)(transfer expand_world pc) /\ heap_wf(freeze out) /\
  pass_arm out ll=(true,lf) /\ log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  eapply (@consume_elaborated_sound no_pred read_nl (fun _=>9) (fun _ _=>false) no_solver consume_start expand_world
    0 expected_expansion shared_plan [] pass_arm shared_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - exact consume_start_model.
  - split; [constructor|discriminate].
  - exact shared_scoped.
  - intros st log v H; exact H.
  - exact actual_shared_consumption.
  - exact shared_log_valid.
Qed.

(* Re-elaborating against the populated consume heap silently drops the
   footprint: the producer needed ownership of cell 2, but the new delta is
   empty. This is a semantic mismatch, even for the tautology *p == *p. *)
Definition cached_expansion := Expansion(Binary eq_value (Sym 0)(Sym 0)) 1 [].
Example expanding_again_loses_the_target_resource :
  expand_expr no_solver consume_start repeated_read 1=Some cached_expansion.
Proof. reflexivity. Qed.
Lemma new_compilation_holds_on_empty_footprint :
  formula_meaning no_pred (fun _=>9) [] (closed_expansion 1 cached_expansion) (wmem expand_world) (fun _=>False).
Proof. split; [apply shared_pure_true|intros a F; contradiction]. Qed.
Lemma original_compilation_requires_the_resource :
  ~formula_meaning no_pred (fun _=>9) [] compiled_shared (wmem expand_world) (fun _=>False).
Proof.
  intros [v [pc [pe [D [Join [[N [Value Foot]] Rest]]]]]].
  apply (proj2(Join 2)); left; apply Foot; reflexivity.
Qed.
Theorem reexpansion_is_not_a_shared_contract :
  formula_meaning no_pred (fun _=>9) [] (closed_expansion 1 cached_expansion) (wmem expand_world) (fun _=>False) /\
  ~formula_meaning no_pred (fun _=>9) [] compiled_shared (wmem expand_world) (fun _=>False).
Proof. split; [exact new_compilation_holds_on_empty_footprint|exact original_compilation_requires_the_resource]. Qed.
Theorem alias_counterexample_survives_compilation pc :
  ~formula_meaning no_pred alias_rho [] (closed_expansion 2 alias_expansion) (wmem alias_world) pc.
Proof.
  intro H; apply (aliased_expansion_unsatisfiable pc).
  destruct (@actual_expansion_scoped alias_expression no_solver empty_expand_entry 2 alias_expansion
    ltac:(intros x Hin; contradiction) ltac:(intros x [<-|[<-|[]]]; lia) alias_expands_separately) as [Le Bound].
  apply (@closed_expansion_meaning no_pred alias_rho 2 alias_expansion (wmem alias_world) pc Le Bound); exact H.
Qed.

Definition capture_example := Expansion(Binary eq_value (Sym 0)(Sym 1)) 2 [Storage(Cell(Lit 2) 0 (Some(Sym 1)))].
Example old_symbol_remains_free : closed_expansion 1 capture_example=
  QExists(QSep(QAtom(QData(QFree(Lit 2)) 0 (Some(QBound 0))))
    (QAtom(QRelation nonzero_values [QBinary eq_value (QFree(Sym 0))(QBound 0)]))).
Proof. reflexivity. Qed.
Example new_supply_does_not_capture_the_old_symbol (Q : nat -> continuation) log :
  produce_elaborated no_solver expand_entry 1 capture_example 4 log Q=
  Q 5 (assume (produce_chunk expand_entry (Storage(Cell(Lit 2) 0 (Some(Sym 4)))))
    (sprop_relation nonzero_values [Binary eq_value (Sym 0)(Sym 4)])) log.
Proof. reflexivity. Qed.

Theorem production_has_the_same_expansion_meaning : exists rho' next out pout ll lf,
  agrees_below 0 zero_rho rho' /\ 0<=next /\ bounded_state next out /\ models no_pred read_nl rho' out expand_world /\
  heap_wf(freeze out) /\ heap_meaning no_pred rho' (h(freeze out)) (wmem expand_world) pout /\
  joins (fun a=>a=1) (fun a=>a=2) pout /\ pass_arm out ll=(true,lf) /\
  log_valid no_pred read_nl ll /\ log_valid no_pred read_nl lf.
Proof.
  eapply (@produce_elaborated_sound no_pred read_nl zero_rho no_solver expand_entry expand_world 0 expected_expansion 0
    (fun a=>a=1) (fun a=>a=2) [] (fun _=>pass_arm) []).
  - exact no_solver_sound.
  - exact expand_entry_models.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - lia.
  - exact shared_scoped.
  - exact expand_old_heap.
  - intros a H; left; exact H.
  - exact expansion_has_sl_witness.
  - intros a H; right; exact H.
  - intros a Two One; congruence.
  - intros next st log v H; exact H.
  - reflexivity.
  - constructor.
Qed.
