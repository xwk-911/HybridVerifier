From Coq Require Import List Arith Lia.
From HybridQCP Require Import Memory Assertions SymbolicState ReadCPS EvalModes Expressions BranchCPS ConditionalEval
  PredicateConsume QuantifiedAssertions QuantifiedSupport ResourceProduction ProduceCPS ProductionBinders
  MemoryFrame ReturnCall FreshCall ConsumeBounds CallBounds CallArguments TemplateCall SourceCall
  SourceExamples CallBoundaryExamples FreshCallExamples CallBoundsExamples InstantiationExamples.
Import ListNotations.
Definition source_pre := QAtom (QData (QBound 0) 0 None).
Definition source_impl : function_semantics := fun fn values w v middle =>
  fn=20 /\ exists a rest, values=a::rest /\ v=41 /\ concrete_write w a 0 42 middle.
Lemma source_contract : declared_contract no_pred source_impl 20 source_pre post_template.
Proof.
  intros rho values w pc Sub Pre; destruct values as [|a values]; [cbn in Pre; contradiction|].
  change (undef_data_at a 0 (wmem w) pc) in Pre.
  destruct Pre as [Nonzero [[old Value] Footprint]].
  assert (wperm w a) as Own by (apply Sub,Footprint; reflexivity).
  split.
  - exists 41,(written_world w a 0 42); split; [reflexivity|].
    exists a,values; split; [reflexivity|]. split; [reflexivity|econstructor; eauto].
  - intros v middle [Fn [a' [rest [Args [Ret Effect]]]]]; inversion Args; subst a' rest; subst v.
    inversion Effect; subst middle.
    exists (fun b => b=a); split.
    + constructor.
      * apply write_away; intros b [Owned Not] Eq; apply Not,Footprint; exact Eq.
      * intros b [Owned Not]; exact Owned.
      * reflexivity.
    + split.
      * exists 42; exists (fun b => b=a),(fun _ => False); split; [intros b Hb F; contradiction|].
        split; [intro b; cbn; tauto|]. split.
        -- split; [exact Nonzero|]. split.
           ++ cbn; unfold write; destruct (Nat.eq_dec a a); congruence.
           ++ intro b; reflexivity.
        -- split; [reflexivity|intros b F; contradiction].
      * split; [intros b ->; exact Own|]. intros b Eq [Owned Not]; apply Not,Footprint; exact Eq.
Qed.
Definition caller_world := World (wmem call_before_world) one_permission
  (fun x => if Nat.eq_dec x 3 then Some 1 else None).
Definition caller_state := State (Snapshot true [old_nl_atom]
  [Storage (Cell (Lit 1) 0 (Some (Lit 7)))] [] [(3,Lit 1)] []) [].
Definition call_arguments_example := [CAtom (EValue (Lit 1))].
Definition choose_atom : plan_selector := fun _ _ _ => PlanAtom.
Lemma choose_atom_scoped : selector_scoped choose_atom.
Proof. intros s args n Bs Ba x H; contradiction. Qed.
Lemma caller_model : models no_pred result_nl (fun _ => 0) caller_state caller_world.
Proof.
  destruct old_call_state_models as [H [O [G [P N]]]].
  split; [exact H|]. split; [constructor|]. split.
  - constructor; [reflexivity|constructor].
  - split; [constructor|]. constructor; [reflexivity|constructor].
Qed.
Definition caller_post_snapshot := Snapshot true [] [Storage (Cell (Lit 1) 0 (Some (Sym 1)))] [] [(3,Lit 1)]
  [sprop_relation stored_is_successor [Sym 1;Sym 0]].
Definition caller_pre_vc := HVC 0 (freeze caller_state) (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition caller_post_vc := HVC 0 caller_post_snapshot (StorageConsume.cell_goal no_pred (Cell (Lit 1) 0 None)).
Definition caller_log := [caller_post_vc;caller_post_vc;caller_pre_vc;caller_pre_vc;caller_pre_vc].
Definition caller_output := State (Snapshot true [NLAtom 1 [Lit 1;Lit 0;Sym 0]]
  [Storage (Cell (Lit 1) 0 (Some (Sym 0)))] [] [(3,Lit 1)]
  [sprop_relation stored_is_successor [Sym 1;Sym 0]]) caller_log.
Example source_call_exact_output (Q : nat -> continuation) :
  exec_source_call no_pred (fun _ _ => false) no_solver result_updater 0 10 caller_state 20 call_arguments_example
    3 0 source_pre post_template choose_atom 0 [] Q = Q 2 caller_output caller_log.
Proof. reflexivity. Qed.
Lemma caller_pre_vc_valid : vc_valid no_pred result_nl caller_pre_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred result_nl rho (freeze caller_state) w
    (Storage (Cell (Lit 1) 0 (Some (Lit 7)))) Model ltac:(left; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 7 (wmem w) p H).
Qed.
Lemma caller_post_vc_valid : vc_valid no_pred result_nl caller_post_vc.
Proof.
  intros rho w Model.
  pose proof (@snapshot_resource_holds no_pred result_nl rho caller_post_snapshot w
    (Storage (Cell (Lit 1) 0 (Some (Sym 1)))) Model ltac:(left; left; reflexivity)) as [p [Sub H]].
  exists p; split; [exact Sub|]. exact (@initialized_implies_permission 1 0 (rho 1) (wmem w) p H).
Qed.
Lemma caller_log_valid : log_valid no_pred result_nl caller_log.
Proof. repeat constructor; auto using caller_pre_vc_valid,caller_post_vc_valid. Qed.
Theorem source_call_example_sound : exists values address,
  arguments_evaluate (fun _ => 0) caller_world call_arguments_example values /\ wenv caller_world 3 = Some address /\
  (exists v middle, source_impl 20 values caller_world v middle) /\
  (forall v middle, source_impl 20 values caller_world v middle ->
    exists rho' next out w' local_log after_log,
      agrees_below 0 (fun _ => 0) rho' /\ 0<next /\ concrete_write middle address 0 v w' /\
      models no_pred result_nl rho' out w' /\ heap_wf (freeze out) /\ bounded_state next out /\
      pass_arm out local_log = (true,after_log) /\ log_valid no_pred result_nl local_log /\ log_valid no_pred result_nl after_log).
Proof.
  eapply (@exec_source_call_sound no_pred result_nl (fun _ => 0) (fun _ _ => false) no_solver result_updater
    0 10 caller_state 20 call_arguments_example 3 0 source_pre post_template choose_atom 0 caller_world source_impl []
    (fun _ => pass_arm) caller_log).
  - exact no_solver_sound.
  - intros id args E; discriminate.
  - intros id args; apply emp_local.
  - exact source_contract.
  - apply result_updater_sound.
  - exact result_updater_scoped.
  - exact choose_atom_scoped.
  - exact caller_model.
  - split; [constructor|discriminate].
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros x H; contradiction.
  - intros next; exact pass_arm_preserves.
  - reflexivity.
  - exact caller_log_valid.
Qed.
Example call_keeps_return_and_existential_distinct :
  h (freeze caller_output) = [Storage (Cell (Lit 1) 0 (Some (Sym 0)))] /\
  pi (freeze caller_output) = [sprop_relation stored_is_successor [Sym 1;Sym 0]].
Proof. split; reflexivity. Qed.
