From Coq Require Import List Arith Bool Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes BranchCPS PredicateConsume
  PredicatePrecision Consolidate StorageConsume ResourceProduction QuantifiedAssertions QuantifiedControl ProductionBinders
  MemoryFrame CallBoundary WriteCPS ReturnCall FreshCall CallBounds TemplateCall
  HybridContracts HybridCallBoundary SourceExamples HybridContractsExamples.
Import ListNotations.
Definition private_permission : permission := fun a=>a=1.
Definition object_permission : permission := fun a=>a=2.
Definition changed_world := written_world hybrid_world 2 0 12.
Definition returned_post := WithNL own_object (QAtom(QData(QFree(Lit 2)) 0 (Some(QFree(Lit 12))))).
Definition call_event_example := CallEvent 0 31 [] (Lit 1) 0 (Lit 5).
Definition mutating_function : function_semantics := fun fn args w v middle=>
  fn=31 /\ args=[] /\ v=5 /\ concrete_write w 2 0 12 middle.
Definition call_snapshot := Snapshot true [own_object]
  [Storage(Cell(Lit 2) 0 (Some(Lit 12)));private_cell] [] [(0,Lit 1)] [sprop_not(sprop_eq(Lit 1)(Lit 2))].
Definition return_write_vc := HVC 0 call_snapshot (cell_goal no_pred (Cell(Lit 1) 0 None)).
Definition return_cached_vc := HVC 0 (freeze(consolidate(State call_snapshot []))) (cell_goal no_pred (Cell(Lit 1) 0 None)).
Definition return_log := return_cached_vc::return_write_vc::hybrid_log.
Definition returned_state := State(Snapshot true [] [Storage(Cell(Lit 1) 0 (Some(Lit 5)))] [] [(0,Lit 1)] [sprop_not(sprop_eq(Lit 2)(Lit 1));sprop_not(sprop_eq(Lit 1)(Lit 2))]) return_log.

Lemma selected_cells_are_private rho : private_resources no_pred rho hybrid_world keep_private private_permission.
Proof.
  intros r p Keep Resource; destruct r as [[a T v]|id args]; [|discriminate].
  destruct a as [a|x|op a|op a b]; try discriminate.
  destruct a as [|[|a]]; try discriminate.
  destruct v; destruct Resource as [_ [_ Foot]]; intros b Own; apply Foot,Own.
Qed.
Lemma mutation_preserves_the_private_local : protected_call_effect hybrid_world private_permission changed_world.
Proof.
  constructor.
  - apply write_away; intros a Own; unfold private_permission in Own; congruence.
  - intros a Own; left; exact Own.
  - reflexivity.
Qed.
Lemma mutation_is_an_actual_call rho : interpreted_call mutating_function rho call_event_example hybrid_world changed_world.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  econstructor; [right; reflexivity|discriminate|reflexivity].
Qed.
Lemma returned_contract_holds rho pc : subperm pc (wperm hybrid_world) ->
  hybrid_meaning no_pred contract_nl rho hybrid_world imprecise_emp pc ->
  hybrid_call_effect imprecise_emp hybrid_world pc private_permission changed_world /\
  hybrid_meaning no_pred contract_nl rho changed_world returned_post object_permission /\
  subperm object_permission (wperm changed_world) /\
  returned_disjoint imprecise_emp hybrid_world pc private_permission object_permission.
Proof.
  intros Sub Pre; split; [exact mutation_preserves_the_private_local|]. split.
  - split; [right; reflexivity|]. split; [discriminate|]. split; [reflexivity|intro a; reflexivity].
  - split; [intros a Own; right; exact Own|]. intros a H2 H1; unfold object_permission,private_permission in *; congruence.
Qed.
Lemma return_write_vc_valid : vc_valid no_pred contract_nl return_write_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred contract_nl rho call_snapshot w private_cell Model
    ltac:(left; right; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 7 (wmem w) p H).
Qed.
Lemma return_cached_vc_valid : vc_valid no_pred contract_nl return_cached_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred contract_nl rho (antecedent return_cached_vc) w private_cell Model
    ltac:(left; right; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 7 (wmem w) p H).
Qed.
Lemma return_log_valid : log_valid no_pred contract_nl return_log.
Proof. constructor; [exact return_cached_vc_valid|]. constructor; [exact return_write_vc_valid|exact hybrid_log_valid]. Qed.
Example hybrid_return_call_exact (Q : nat -> continuation) :
  hybrid_return_call no_pred contract_nl (fun _ _=>false) no_solver keep_private empty_call_updater 0
    hybrid_entry hybrid_entry call_event_example imprecise_emp PlanAtom returned_post 0 [] Q = Q 0 returned_state return_log.
Proof. reflexivity. Qed.
Example post_produce_replaces_the_old_object_fact (Q : nat -> continuation) :
  hybrid_contract_call no_pred contract_nl (fun _ _=>false) no_solver keep_private hybrid_entry
    imprecise_emp PlanAtom returned_post 0 [] Q=Q 0 (State call_snapshot hybrid_log) hybrid_log.
Proof. reflexivity. Qed.
Theorem hybrid_return_call_models_real_mutation : exists rho' next out w' ll lf,
  agrees_below 0 (fun _=>0) rho' /\ 0<=next /\ concrete_write changed_world 1 0 5 w' /\
  models no_pred contract_nl rho' out w' /\ heap_wf(freeze out) /\ bounded_state next out /\
  pass_arm out ll=(true,lf) /\ log_valid no_pred contract_nl ll /\ log_valid no_pred contract_nl lf.
Proof.
  eapply (@hybrid_return_call_sound no_pred contract_nl (fun _=>0) (fun _ _=>false) no_solver keep_private
    empty_call_updater 0 hybrid_entry hybrid_entry call_event_example imprecise_emp PlanAtom returned_post 0
    private_permission object_permission mutating_function hybrid_world changed_world [] (fun _=>pass_arm) return_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - apply empty_call_updater_sound.
  - exact empty_call_updater_scoped.
  - apply selected_cells_are_private.
  - apply hybrid_entry_model.
  - apply hybrid_entry_model.
  - split; [constructor; [exact I|constructor]|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - apply mutation_is_an_actual_call.
  - apply returned_contract_holds.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact return_log_valid.
Qed.

(* The precise SL frame for phi=emp would prohibit this valid NL-described
   effect. Conversely, preserving a cached old value would misrepresent it. *)
Theorem explicit_emp_is_not_the_whole_callee_effect :
  ~call_frame_effect hybrid_world (fun _=>False) changed_world.
Proof.
  intro Effect; pose proof (call_frame_memory Effect (a:=2) ltac:(split; [right; reflexivity|tauto])) as E.
  cbn in E; discriminate.
Qed.
Theorem old_optimistic_value_is_false_after_call rho :
  ~holds_in (resource_meaning no_pred rho object_cell) changed_world.
Proof.
  intros [p [Sub [N [Value Foot]]]]; cbn in Value; discriminate.
Qed.
Theorem exposed_object_is_not_private :
  ~protected_call_effect hybrid_world object_permission changed_world.
Proof.
  intro Effect; pose proof (protected_memory Effect 2 eq_refl) as E; cbn in E; discriminate.
Qed.
Example imprecision_survives_empty_updated_nl :
  eta(freeze returned_state)=[] /\ isHybrid(freeze returned_state)=true /\ hopt(freeze returned_state)=[].
Proof. repeat split; reflexivity. Qed.
