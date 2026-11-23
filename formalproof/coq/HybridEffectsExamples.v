From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ProductionBinders MemoryFrame WriteCPS WriteBounds ReturnCall CallBounds CallBoundary
  CallArguments SourceCall AssignmentCPS ProgramExec StorageShape HybridContracts HybridCallBoundary HybridInstantiation
  HybridTemplateCall HybridSourceCall HybridProgram HybridPreconditions HybridEffects HybridHavoc HybridLoopEffects
  Havoc HavocExit LoopBackedge LoopPrefixes SourceExamples SourceCallExamples HybridTemplateExamples HybridProgramExamples.
Import ListNotations.
Definition framed_specs : hybrid_specification_table := fun _=>HybridFunctionSpec
  parameter_pre parameter_post choose_atom keep_nothing outside_arguments.
Lemma framed_contract fn : hybrid_declared_contract no_pred parameter_nl hybrid_bit_impl fn outside_arguments parameter_pre parameter_post.
Proof. exact bit_hybrid_contract. Qed.
Lemma framed_interfaces : hybrid_interfaces no_pred parameter_nl (fun _ _=>false) no_solver
  empty_write_updater empty_call_updater framed_specs hybrid_bit_impl.
Proof.
  constructor.
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_write_updater_sound.
  - exact empty_write_updater_scoped.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - exact framed_contract.
  - intro fn; exact choose_atom_scoped.
  - intros fn s args rho w n M Bs Ba rho' Agree r p Kept; discriminate.
Qed.
Definition two_world := World
  (fun a=>if Nat.eq_dec a 1 then Some(0,Some 7) else if Nat.eq_dec a 2 then Some(0,Some 9) else None)
  (fun a=>a=1 \/ a=2) (fun x=>if Nat.eq_dec x 3 then Some 1 else if Nat.eq_dec x 4 then Some 2 else None).
Definition two_state := State(Snapshot true []
  [Storage(Cell(Lit 1) 0 (Some(Lit 7)));Storage(Cell(Lit 2) 0 (Some(Lit 9)))] [] [(3,Lit 1);(4,Lit 2)] []) [].
Definition write_private := PAssign 11 (LocalLvalue 4) (CAtom(EValue(Lit 42))) 0.
Definition call_bit := PCall 10 40 [CAtom(EValue(Lit 1))] 3 0.
Definition with_private_body := PSeq write_private call_bit.
Definition before_call := written_world two_world 2 0 42.
Definition after_body := written_world (written_world before_call 1 0 2) 1 0 1.
Definition phi_footprint : permission := fun _=>False.
Definition body_events := [Wrote 2;call_event parameter_pre phi_footprint (outside_arguments [1] before_call);Wrote 1].
Lemma actual_private_body : hybrid_effect_run no_pred parameter_nl framed_specs hybrid_bit_impl (fun _=>0)
  two_world with_private_body after_body body_events.
Proof.
  apply HE_seq with (w1:=before_call) (ea:=[Wrote 2])
    (eb:=[call_event parameter_pre phi_footprint (outside_arguments [1] before_call);Wrote 1]).
  - econstructor; [constructor; reflexivity|constructor; constructor|].
    econstructor; [right; reflexivity|discriminate|reflexivity].
  - eapply HE_call with (values:=[1]) (address:=1) (result:=1) (middle:=written_world before_call 1 0 2) (pc:=phi_footprint).
    + constructor; [constructor; constructor|constructor].
    + reflexivity.
    + intros a F; contradiction.
    + split; [split; [left; reflexivity|split; [discriminate|exists 7; reflexivity]]|intros a F; contradiction].
    + split; [reflexivity|]. exists 1,[]; split; [reflexivity|]. split; [right; reflexivity|].
      econstructor; [left; reflexivity|discriminate|reflexivity].
    + constructor.
      * apply write_away; intros a [Own Not] Eq; apply Not; left; symmetry; exact Eq.
      * intros a [Own Not]; exact Own.
      * reflexivity.
    + econstructor; [left; reflexivity|discriminate|reflexivity].
Qed.
Example explicit_emp_does_not_bound_the_call_effect :
  (forall a, ~phi_footprint a) /\ ~event_preserves (call_event parameter_pre phi_footprint (outside_arguments [1] before_call)) 1.
Proof. split; [intros a F; exact F|intros [Own Not]; apply Not; left; reflexivity]. Qed.
Example callee_protects_the_other_local :
  event_preserves (call_event parameter_pre phi_footprint (outside_arguments [1] before_call)) 2.
Proof. split; [right; reflexivity|intros [Bad|[]]; discriminate]. Qed.
Example a_write_changes_value_but_preserves_storage :
  ~events_preserve body_events 2 /\ events_preserve_storage body_events 2 /\
  wmem two_world 2=Some(0,Some 9) /\ wmem after_body 2=Some(0,Some 42).
Proof.
  split; [intro All; pose proof (Forall_inv All) as Ne; apply Ne; reflexivity|].
  split.
  - constructor; [exact I|]. constructor; [exact callee_protects_the_other_local|]. constructor; [exact I|constructor].
  - split; reflexivity.
Qed.
Definition private_resource := Storage(Cell(Lit 2) 0 (Some(Lit 9))).
Definition keep_private r := match r with Storage(Cell(Lit 2) _ _) => true | _=>false end.
Definition select_private := keep_private.
Lemma private_havoc_scope : traced_heap_scope select_private no_pred (fun _=>0) two_world body_events [private_resource].
Proof.
  intros r [<-|[]]; exact (proj1(proj2 a_write_changes_value_but_preserves_storage)).
Qed.
Theorem omitting_the_modified_local_from_havoc_is_invalid :
  ~traced_heap_scope (fun _=>false) no_pred (fun _=>0) two_world body_events [private_resource].
Proof.
  intro Scope; specialize (Scope private_resource (or_introl eq_refl)); cbn [traced_resource_scope] in Scope.
  assert (resource_meaning no_pred (fun _=>0) private_resource (wmem two_world) (fun a=>a=2)) as Cell.
  { split; [discriminate|]. split; [reflexivity|intro a; reflexivity]. }
  exact (proj1 a_write_changes_value_but_preserves_storage (Scope _ Cell 2 eq_refl)).
Qed.

Lemma two_model rho : models no_pred parameter_nl rho two_state two_world.
Proof.
  split.
  - exists (fun a=>a=1 \/ a=2); split; [intros a H; exact H|].
    exists (fun a=>a=1),(fun a=>a=2); split; [intros a H1 H2; congruence|].
    split; [intro a; reflexivity|]. split.
    + split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + exists (fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; cbn; tauto|]. split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * intros a F; contradiction.
  - split; [constructor|]. split; [constructor; [reflexivity|constructor; [reflexivity|constructor]]|].
    split; constructor.
Qed.
Definition private_seed := State(Snapshot false [] [Storage(Cell(Lit 2) 0 (Some(Sym 0)))] [] [(3,Lit 1);(4,Lit 2)] []) [].
Example actual_private_seed : loop_seed keep_private select_private two_state 0=(private_seed,1).
Proof. reflexivity. Qed.
Theorem actual_body_supplies_private_seed : exists rho',
  models no_pred parameter_nl rho' private_seed after_body /\ rho' 0=42.
Proof.
  destruct (hybrid_effects_preserve actual_private_body) as [Frame Shape].
  destruct (@traced_loop_body_seed no_pred parameter_nl (fun _=>0) two_world after_body body_events two_state 0 keep_private select_private
    ltac:(intros id args; apply emp_local) Frame Shape (two_model(fun _=>0)) ltac:(intros x H; contradiction) private_havoc_scope)
    as [rho' [Agree [Le [Model Rest]]]].
  rewrite actual_private_seed in Model; cbn in Model.
  exists rho'; split; [exact Model|].
  pose proof (@snapshot_resource_holds no_pred parameter_nl rho' (freeze private_seed) after_body
    (Storage(Cell(Lit 2) 0 (Some(Sym 0)))) Model ltac:(left; left; reflexivity)) as Stored.
  pose proof (@storage_holds_cell no_pred rho' after_body (Cell(Lit 2) 0 (Some(Sym 0))) Stored) as [_ [_ Value]].
  cbn in Value; congruence.
Qed.
Definition consumed_one : permission := fun a=>a=1.
Definition residual := State(Snapshot true [] [private_resource] [private_resource] [(3,Lit 1);(4,Lit 2)] []) [].
Lemma residual_model rho : symbolic_models no_pred rho (freeze residual) (transfer two_world consumed_one).
Proof.
  split.
  - exists (fun a=>a=2); split.
    + intros a ->; split; [right; reflexivity|discriminate].
    + exists (fun a=>a=2),(fun _=>False); split; [intros a H F; contradiction|].
      split; [intro a; cbn; tauto|]. split.
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
      * intros a F; contradiction.
  - split.
    + constructor; [|constructor]. exists (fun a=>a=2); split.
      * intros a ->; split; [right; reflexivity|discriminate].
      * split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
    + split; [constructor; [reflexivity|constructor; [reflexivity|constructor]]|constructor].
Qed.
Definition private_exit := State(Snapshot true [] [Storage(Cell(Lit 2) 0 (Some(Sym 0)))] [] [(3,Lit 1);(4,Lit 2)] []) [].
Example actual_private_exit : loop_exit_seed no_solver select_private residual 0=(private_exit,1).
Proof. reflexivity. Qed.
Theorem actual_body_supplies_exit_seed : exists rho',
  models no_pred parameter_nl rho' private_exit after_body /\ rho' 0=42.
Proof.
  destruct (hybrid_effects_preserve actual_private_body) as [Frame Shape].
  assert (forall a, subtract_perm(wperm two_world) consumed_one a ->
    (forall t, In t (havoc_addresses select_private(h(freeze residual))) -> a<>denote(fun _=>0)t) ->
    events_preserve body_events a) as Covered.
  { intros a [[One|Two] Not] Away; [contradiction|].
    exfalso; apply (Away(Lit 2)); [left; reflexivity|exact Two]. }
  destruct (@traced_loop_exit_seed no_pred parameter_nl (fun _=>0) two_world after_body body_events consumed_one residual 0 no_solver select_private
    ltac:(intros id args; apply emp_local) no_solver_sound Frame Shape (residual_model(fun _=>0))
    ltac:(split; [constructor; [exact I|constructor]|discriminate]) ltac:(intros x H; contradiction)
    private_havoc_scope Covered) as [rho' [A [Le [Model Rest]]]].
  rewrite actual_private_exit in Model; cbn in Model.
  exists rho'; split; [exact Model|].
  pose proof (@snapshot_resource_holds no_pred parameter_nl rho' (freeze private_exit) after_body
    (Storage(Cell(Lit 2) 0 (Some(Sym 0)))) Model ltac:(left; left; reflexivity)) as Stored.
  pose proof (@storage_holds_cell no_pred rho' after_body (Cell(Lit 2) 0 (Some(Sym 0))) Stored) as [_ [_ Value]].
  cbn in Value; congruence.
Qed.
Theorem old_private_cache_cannot_survive_the_write :
  ~holds_in (resource_meaning no_pred (fun _=>0) private_resource) after_body.
Proof. intros [p [Sub [N [Value Foot]]]]; discriminate Value. Qed.

(* Actual CPS evidence, separately from the concrete effect/shape regression
   above: the existing branching call program proves all of its preconditions,
   so the effect trace is derived, not supplied as a soundness premise. *)
Theorem checked_branching_program_has_effects after :
  program_runs hybrid_bit_impl (fun _=>0) caller_world hybrid_bit_program after ->
  exists events, hybrid_effect_run no_pred parameter_nl framed_specs hybrid_bit_impl (fun _=>0)
    caller_world hybrid_bit_program after events /\ traced_frame events caller_world after /\ traced_storage events caller_world after.
Proof.
  intro Actual.
  eapply (@verified_hybrid_execution_has_effects hybrid_bit_program no_pred parameter_nl hybrid_bit_impl
    (fun _ _=>false) no_solver empty_write_updater empty_call_updater framed_specs 0 hybrid_caller_state caller_world
    (fun _=>0) 0 [] (fun _=>pass_arm) hybrid_bit_log after).
  - exact framed_interfaces.
  - exact hybrid_caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros n st logs vc H; exact H.
  - reflexivity.
  - exact hybrid_bit_log_valid.
  - exact Actual.
Qed.
