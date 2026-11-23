From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision ConsumeSplit ConditionalConsume Consolidate QuantifiedAssertions QuantifiedControl
  HybridContracts HybridWellFormed SourceExamples ProductionExamples.
Import ListNotations.
Definition private_cell := Storage(Cell(Lit 1) 0 (Some(Lit 7))).
Definition object_cell := Storage(Cell(Lit 2) 0 (Some(Lit 9))).
Definition hybrid_entry := State(Snapshot true [] [private_cell;object_cell] [object_cell] [(0,Lit 1)] []) [].
Definition hybrid_world := World production_memory (fun a=>a=1 \/ a=2) (fun x=>if Nat.eq_dec x 0 then Some 1 else None).
Definition contract_nl : nl_interpretation := fun id _ w=>if Nat.eqb id 0 then wperm w 2 else False.
Definition own_object := NLAtom 0 [].
Definition false_description := NLAtom 1 [].
Definition keep_private r := match r with Storage(Cell(Lit 1) _ _) => true | _=>false end.
Definition imprecise_emp := WithNL own_object QEmp.
Definition rejected_emp := WithNL false_description QEmp.
Definition emp_control_vc := HVC 0 (freeze hybrid_entry) (control_goal no_pred (FSpine CEmp)).
Definition emp_formula_vc := HVC 0 (freeze hybrid_entry) (assertion_goal no_pred QEmp).
Definition outer_vc f := HVC 0 (freeze hybrid_entry) (hybrid_goal no_pred contract_nl f).
Definition hybrid_log := [emp_control_vc;emp_formula_vc;outer_vc imprecise_emp].
Definition hybrid_out := hybrid_residual keep_private (consolidate (State(freeze hybrid_entry) hybrid_log)).
Lemma hybrid_entry_model rho : models no_pred contract_nl rho hybrid_entry hybrid_world.
Proof.
  split.
  - exists (fun a=>a=1 \/ a=2); split; [intros a H; exact H|].
    exists (fun a=>a=1),(fun a=>a=2); split; [intros a H1 H2; congruence|].
    split; [intro a; reflexivity|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + exists (fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; cbn; tauto|]. split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * intros a H; contradiction.
  - split.
    + constructor; [|constructor]. exists (fun a=>a=2); split; [intros a H; right; exact H|].
      split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Example consume_imprecise_emp_exact (Q : continuation) :
  consume_hybrid no_pred contract_nl (fun _ _=>false) no_solver keep_private hybrid_entry imprecise_emp PlanAtom [] Q=
    Q hybrid_out hybrid_log.
Proof. reflexivity. Qed.
Example imprecise_consumption_retains_only_the_residual_local :
  h(freeze hybrid_out)=[private_cell] /\ hopt(freeze hybrid_out)=[] /\ eta(freeze hybrid_out)=[] /\ isHybrid(freeze hybrid_out)=true.
Proof. repeat split; reflexivity. Qed.
Example precise_target_does_not_clear_the_heaps (Q : continuation) :
  consume_hybrid no_pred contract_nl (fun _ _=>false) no_solver keep_private hybrid_entry (Formal QEmp) PlanAtom [] Q=
    Q (consolidate(State(freeze hybrid_entry) [emp_control_vc;emp_formula_vc])) [emp_control_vc;emp_formula_vc].
Proof. reflexivity. Qed.
Lemma hybrid_log_valid : log_valid no_pred contract_nl hybrid_log.
Proof.
  constructor.
  - intros rho w Model; exists (fun _=>False); split; intros a H; contradiction.
  - constructor.
    + intros rho w Model; exists (fun _=>False); split; intros a H; contradiction.
    + constructor; [|constructor]. intros rho w Model.
      pose proof (@snapshot_resource_holds no_pred contract_nl rho (freeze hybrid_entry) w object_cell Model
        ltac:(right; left; reflexivity)) as H.
      pose proof (@storage_holds_cell no_pred rho w (Cell(Lit 2) 0 (Some(Lit 9))) H) as [Own Rest].
      exists (fun _=>False); split; [intros a F; contradiction|]. split; [exact Own|intros a F; contradiction].
Qed.
Theorem hybrid_consume_has_a_real_residual : exists pc out ll lf,
  subperm pc (wperm hybrid_world) /\ hybrid_meaning no_pred contract_nl (fun _=>0) hybrid_world imprecise_emp pc /\
  symbolic_models no_pred (fun _=>0) (freeze out) (transfer hybrid_world pc) /\ heap_wf(freeze out) /\
  bounded_state 0 out /\ pass_arm out ll=(true,lf) /\ log_valid no_pred contract_nl ll /\ log_valid no_pred contract_nl lf.
Proof.
  eapply (@consume_hybrid_sound_bounded no_pred contract_nl (fun _=>0) (fun _ _=>false) no_solver keep_private
    hybrid_entry hybrid_world imprecise_emp PlanAtom [] pass_arm hybrid_log 0).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - apply hybrid_entry_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exact pass_arm_preserves.
  - reflexivity.
  - exact hybrid_log_valid.
Qed.
Definition rejected_log := [emp_control_vc;emp_formula_vc;outer_vc rejected_emp].
Example false_nl_still_generates_a_verification_obligation :
  consume_hybrid no_pred contract_nl (fun _ _=>false) no_solver keep_private hybrid_entry rejected_emp PlanAtom [] pass_arm=
    (true,rejected_log).
Proof. reflexivity. Qed.
Theorem false_nl_is_not_assumed_to_validate_itself : ~log_valid no_pred contract_nl rejected_log.
Proof.
  intro Valid; apply Forall_forall with (x:=outer_vc rejected_emp) in Valid; [|cbn; auto].
  pose proof (Valid (fun _=>0) hybrid_world (hybrid_entry_model (fun _=>0))) as [p [Sub [FalseNL Rest]]]; exact FalseNL.
Qed.
Example already_consumed_resources_are_not_restored :
  fst(consume_hybrid no_pred contract_nl (fun _ _=>false) no_solver (fun _=>true) hybrid_entry
    (WithNL own_object (QAtom(QData(QFree(Lit 2)) 0 None))) PlanAtom []
    (fun out log=>(Nat.eqb (length(h(freeze out))) 0,log)))=true.
Proof. reflexivity. Qed.

Definition precise_seed := State(Snapshot false [] [private_cell] [] [(0,Lit 1)] []) [].
Definition produced_contract := WithNL own_object (QExists(QAtom(QData(QFree(Lit 2)) 0 (Some(QBound 0))))).
Definition produced_twice := State(Snapshot true [own_object]
  [Storage(Cell(Lit 2) 0 (Some(Sym 1)));private_cell] [] [(0,Lit 1)] []) [].
Example well_formed_keeps_one_nl_and_one_resource (Q : nat -> continuation) :
  well_formed_hybrid no_solver precise_seed produced_contract 0 [] Q=Q 2 produced_twice [].
Proof. reflexivity. Qed.
Lemma precise_seed_model : models no_pred contract_nl (fun _=>0) precise_seed hybrid_world.
Proof.
  split.
  - exists (fun a=>a=1); split; [intros a H; left; exact H|].
    exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor]|]. split; constructor.
Qed.
Theorem hybrid_well_formed_models_the_result : exists rho' next out pout ll lf,
  agrees_below 0 (fun _=>0) rho' /\ 0<=next /\ bounded_state next out /\
  models no_pred contract_nl rho' out hybrid_world /\ heap_wf(freeze out) /\
  heap_meaning no_pred rho' (h(freeze out)) (wmem hybrid_world) pout /\
  joins (fun a=>a=1) (fun a=>a=2) pout /\ pass_arm out ll=(true,lf) /\
  log_valid no_pred contract_nl ll /\ log_valid no_pred contract_nl lf.
Proof.
  eapply (@well_formed_hybrid_sound no_pred contract_nl (fun _=>0) no_solver precise_seed hybrid_world
    produced_contract 0 (fun a=>a=1) (fun a=>a=2) [] (fun _=>pass_arm) []).
  - exact no_solver_sound.
  - exact precise_seed_model.
  - split; [constructor|reflexivity].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - exists (fun a=>a=1),(fun _=>False); split; [intros a H F; contradiction|].
    split; [intro a; cbn; tauto|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + intros a F; contradiction.
  - intros a H; left; exact H.
  - split; [right; reflexivity|]. exists 9; split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - intros a H; right; exact H.
  - intros a H2 H1; congruence.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - constructor.
Qed.
